import Proofs.PeerEvictX86_64Setup
import Proofs.OnStreamCloseX86_64Ready
import Proofs.GSAllocX86_64Segments
import Proofs.GSAllocWords
import Proofs.PeerEvictX86_64Memory
namespace Libp2p.GSAlloc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


theorem loaded {n : Mem} (e : Boundary r b s q) (h : Stable (owned s q) s.mem n) :
    ImageLoaded b n := by
  unfold ImageLoaded
  rw [← e.codeImage]
  apply List.map_congr_left
  intro i hi
  apply congrArg UInt8.ofBitVec
  exact h _ fun hz => (e.separate _ hz).1 ⟨i,List.mem_range.mp hi,rfl⟩



theorem initial (s : Cpu) (q : Request) : Stable (owned s q) s.mem s.mem :=
  fun _ _ => rfl

variable {m n : Mem} {P Q : Val → Prop}


abbrev Intact (s : Cpu) (q : Request) (m : Mem) := Stable (owned s q) s.mem m

def Before (s : Cpu) (q : Request) (m : Mem) :=
  Intact s q m ∧ read m (ptr s+1976) = word q.used

theorem intactStore (h : Intact s q m) {i : Nat} (si : Slot q i) (x : Word) :
    Intact s q (write m (ptr s+word i) x) :=
  h.word (fun _ a => .inr ⟨i,si,a⟩)

theorem output (s : Cpu) (q : Request) (x : Word) :
    Intact s q (write s.mem (out s) x) :=
  (initial s q).word (fun _ a => .inl a)

theorem outputRead (e : Boundary r b s q) {i : Nat} (si : Slot q i) (x : Word) :
    read (write s.mem (out s) x) (ptr s+word i) = read s.mem (ptr s+word i) := by
  have h : Stable (Region (out s) 8) s.mem (write s.mem (out s) x) :=
    Stable.word (m := s.mem) (n := s.mem) (fun _ _ => rfl) (fun _ a => a)
  exact h.read (e.output i si)

theorem afterOut (e : Boundary r b s q) (x : Word) :
    Before s q (write s.mem (out s) x) :=
  ⟨output _ _ _,(outputRead e (usageSlot e.valid) x).trans e.fields.used⟩

theorem Before.store (v : Valid q) (h : Before s q m) {i : Nat} (si : Slot q i) (ne : i ≠ 1976) (x : Word) :
    Before s q (write m (ptr s+word i) x) := by
  refine ⟨Libp2p.GSAlloc.X86_64.intactStore h.1 si x,Eq.trans ?_ h.2⟩
  have stable : Stable (Region (ptr s+word i) 8) m (write m (ptr s+word i) x) :=
    Stable.word (m := m) (n := m) (fun _ _ => rfl) (fun _ a => a)
  apply stable.read
  rintro _ ⟨y,hy,rfl⟩ ⟨z,hz,eq⟩
  exact apartWords v si (usageSlot v) ne (ptr s) hz hy eq.symm


def Frame (s t : Cpu) (pc : Word) :=
  t.rip = pc ∧ t.ms = none ∧ Kept s t ∧ t.regs.rsp = s.regs.rsp

def Loop (s t : Cpu) (_q : Request) (pc : Word) (k : Nat) (size : Word) :=
  Frame s t pc ∧ t.regs.rdi = ptr s ∧ t.regs.rsi = size ∧
  t.regs.rcx = word k ∧ t.regs.r8 = word (2^k) ∧ t.regs.r9 = ptr s+word (head k)

def Sizing (b : Word) (s t : Cpu) (q : Request) (k : Nat) :=
  Loop s t q (b+25) k (word q.bytes) ∧ t.regs.rdx = out s ∧ t.mem = s.mem

def Seeking (b : Word) (s t : Cpu) (q : Request) (j k : Nat) :=
  Loop s t q (b+65) k (word (2^j)) ∧ t.regs.rdx = out s ∧ t.mem = s.mem

def Selected (b : Word) (s t : Cpu) (q : Request) (j k pos : Nat) :=
  Loop s t q (b+149) k (word (2^j)) ∧
  t.regs.r10 = word pos ∧ t.regs.r11 = ptr s+word (q.start+pos) ∧ t.regs.rdx = out s ∧ Before s q t.mem

def Splitting (b : Word) (s t : Cpu) (q : Request) (j k pos : Nat) :=
  Loop s t q (b+173) k (word (2^j)) ∧
  t.regs.r10 = word pos ∧ t.regs.r11 = ptr s+word (q.start+pos) ∧ Before s q t.mem

def Done (s t : Cpu) (q : Request) :=
  Preserved s t ∧ t.regs.rax = 0 ∧ Intact s q t.mem

open OnStreamClose.X86_64 (eqFlag neFlag)

theorem geFlag (x y : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q x y f) = decide (y.toNat ≤ x.toNat) := by
  rw [OnStreamClose.X86_64.aeFlag]
  apply Bool.eq_iff_iff.mpr
  simp [BitVec.lt_def]

theorem aboveFlag (x y : Val) (f : Flags) :
    Cc.eval .a (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  change (Cc.eval .ae (Flags.sub .q x y f) && !Cc.eval .e (Flags.sub .q x y f)) = _
  rw [geFlag,eqFlag]
  apply Bool.eq_iff_iff.mpr
  simp [←BitVec.toNat_inj]
  omega


end Libp2p.GSAlloc.X86_64
