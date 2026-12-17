import Proofs.MsTakeX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.MsTake.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}



theorem unequal (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) := by
  change (!Cc.eval .e (Flags.sub .q a b f)) = _
  rw [OnStreamClose.X86_64.eqFlag]

theorem below (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  rw [PeerEvict.X86_64.carry]; rfl

theorem aboveEq (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = !decide (a < b) := by
  change (!Cc.eval .b (Flags.sub .q a b f)) = _
  rw [below]

theorem swap (a b c : Val) : a + (b + c) = b + (a + c) := by
  rw [←BitVec.add_assoc,BitVec.add_comm a b,BitVec.add_assoc]

def updated : Stage → Option Nat
  | .report w _ => w
  | _ => none

def AtStage (b : Word) (t : Cpu) : Stage → Prop
  | .outer => t.rip = b+14
  | .scan k a => t.rip = b+63 ∧ t.regs.r10 = word k ∧ t.regs.rcx = word (7*k) ∧ t.regs.r11 = a
  | .check k v => t.rip = b+143 ∧ t.regs.r10 = word k ∧ t.regs.r11 = v
  | .report _ o => t.rip = b+203 ∧ t.regs.rax = o.code

def Frame (s t : Cpu) (q : Request) (j : Nat) :=
  t.ms = none ∧ ptr t = ptr s ∧ arg t = source q (arg s) ∧ actions t = actions s ∧
    t.regs.r8 = word j ∧ t.regs.r9 = word (size q j) ∧ t.regs.rsp = s.regs.rsp

def Inv (b : Word) (s t : Cpu) (q : Request) (j : Nat) (f : Stage) :=
  Frame s t q j ∧ AtStage b t f ∧ t.mem = finish write (data s q j) (ptr s) (updated f) ∧ Kept s t

def Check (r : Rights) (b : Word) (s t : Cpu) (q : Request) (l : Label) (j : Nat) (f : Stage) :=
  let xs := path l.block
  Located b t xs ∧ trace t xs = blockTrace b s q l ∧
  (∀ o ∈ blockTrace b s q l, permits r o) ∧ Inv b s (roll t xs) q j f

def Begin (r : Rights) (b : Word) (s : Cpu) (q : Request) :=
  Located b s startPath ∧ trace s startPath = startPath.map (event b s q 0 0) ∧
  (∀ o ∈ startPath.map (event b s q 0 0), permits r o) ∧ Inv b s (roll s startPath) q 0 .outer

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

theorem byteLoad (m : Mem) (p : Word) :
    Value.trunc .d (Value.zext .b (m.readSize .b p)) = (m.read p).setWidth 64 := by
  have test (x : Byte) : Value.trunc .d (Value.zext .b (x.setWidth 64)) = x.setWidth 64 := by
    decide +revert +kernel
  have rd : m.readSize .b p = (m.read p).setWidth 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  rw [rd,test]

theorem byteStore (m : Mem) (p : Word) (x : Byte) :
    m.writeSize .b p (Value.trunc .b (x.setWidth 64)) = m.write p x := by
  rw [VarintPut.X86_64.write_byte]
  simp

theorem byteAddress (p k : Word) : p + (k + 24) = buffer p+k := by
  rw [BitVec.add_comm k, ← BitVec.add_assoc];rfl

theorem byteAddress' (p k : Word) : p + (k + 24#64) = buffer p+k := byteAddress _ _

theorem shiftOk (k : Nat) (early : k < 9) :
    Flags.shiftCount .q ((Value.trunc .b (word (7*k))).setWidth 8) = 7*k := by
  have ok : ∀ i : Fin 9, Flags.shiftCount .q ((Value.trunc .b (word (7*i.val))).setWidth 8) = 7*i.val := by
    decide +kernel
  exact ok ⟨k,early⟩

theorem shiftKeeps (s : Cpu) (k : Nat) :
    (VarintGet.X86_64.shifted s k).fsBase = s.fsBase ∧
    (VarintGet.X86_64.shifted s k).gsBase = s.gsBase ∧
    (VarintGet.X86_64.shifted s k).mmx = s.mmx ∧
    (VarintGet.X86_64.shifted s k).mxcsr = s.mxcsr ∧
    (VarintGet.X86_64.shifted s k).xmm = s.xmm := by
  unfold VarintGet.X86_64.shifted
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Libp2p.MsTake.X86_64
