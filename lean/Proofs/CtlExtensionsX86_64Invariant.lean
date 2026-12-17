import Proofs.CtlExtensionsX86_64Memory
import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
namespace Libp2p.CtlExtensions.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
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

def AtStage (b : Word) (t : Cpu) (q : Request) (n : Nat) : Stage → Prop
  | .initial => t.rip = b+49 ∧ t.regs.rdx = word n ∧ t.regs.r10 = word q.input.length ∧ t.regs.r11 = 0
  | .scan k j a => t.rip = b+73 ∧ t.regs.rdx = word n ∧ t.regs.r10 = word q.input.length ∧ t.regs.r11 = k ∧ t.regs.rcx = word (7*j) ∧ t.regs.r8 = a
  | .parsed k a => t.rip = b+139 ∧ t.regs.rdx = word n ∧ t.regs.r10 = word q.input.length ∧ t.regs.r11 = k ∧ t.regs.r8 = a
  | .fixed k w j a => t.rip = b+237 ∧ t.regs.rdx = word n ∧ t.regs.r10 = word (8*w) ∧ t.regs.r11 = k ∧ t.regs.rcx = word (8*j) ∧ t.regs.r8 = a
  | .report o => t.rip = b+355 ∧ t.regs.r10 = o.found ∧ t.regs.r11 = o.key ∧ t.regs.rcx = o.value ∧ t.regs.r8 = o.length ∧ t.regs.rdx = o.next

def Frame (s t : Cpu) (q : Request) :=
  t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧ ptr t = source q (ptr s) ∧ arg t = arg s

def Inv (prev : Word) (b : Word) (s t : Cpu) (q : Request) (j : Nat) (f : Stage) :=
  t.regs.rax = prev ∧ Frame s t q ∧ AtStage b t q j f ∧ t.mem = s.mem ∧ Kept s t

def Check (prev : Word) (r : Rights) (b : Word) (s t : Cpu) (q : Request) (l : Label) (j : Nat) (f : Stage) :=
  let xs := path l.block
  Located b t xs ∧ trace t xs = blockTrace b s q l ∧
  (∀ o ∈ blockTrace b s q l, permits r o) ∧ Inv prev b s (roll t xs) q j f

def Begin (r : Rights) (b : Word) (s : Cpu) (q : Request) :=
  Located b s startPath ∧ trace s startPath = startPath.map (event b s q 0) ∧
  (∀ o ∈ startPath.map (event b s q 0), permits r o) ∧ Inv 0 b s (roll s startPath) q 0 .initial

theorem keepReg (i : BitVec 5) (hi : 16 ≤ i.toNat) (j : BitVec 5) (hj : j.toNat < 16) :
    i ≠ j := by intro eq; subst i; omega

theorem byteLoad (m : Mem) (p : Word) :
    Value.trunc .d (Value.zext .b (m.readSize .b p)) = (m.read p).setWidth 64 := by
  have test (x : Byte) : Value.trunc .d (Value.zext .b (x.setWidth 64)) = x.setWidth 64 := by
    decide +revert +kernel
  have rd : m.readSize .b p = (m.read p).setWidth 64 := by
    simp [Mem.readSize,Mem.readN,Size.bytes]
  rw [rd,test]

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

theorem shiftByte (k : Nat) (early : k < 8) :
    Flags.shiftCount .q ((Value.trunc .b (word (8*k))).setWidth 8) = 8*k := by
  have ok : ∀ i : Fin 8, Flags.shiftCount .q ((Value.trunc .b (word (8*i.val))).setWidth 8) = 8*i.val := by
    decide +kernel
  exact ok ⟨k,early⟩

theorem shiftKeeps9 (s : Cpu) (k : Nat) :
    (shifted9 s k).fsBase = s.fsBase ∧
    (shifted9 s k).gsBase = s.gsBase ∧
    (shifted9 s k).mmx = s.mmx ∧
    (shifted9 s k).mxcsr = s.mxcsr ∧
    (shifted9 s k).xmm = s.xmm := by
  unfold shifted9
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem shiftKeeps10 (s : Cpu) (k : Nat) :
    (shifted10 s k).fsBase = s.fsBase ∧
    (shifted10 s k).gsBase = s.gsBase ∧
    (shifted10 s k).mmx = s.mmx ∧
    (shifted10 s k).mxcsr = s.mxcsr ∧
    (shifted10 s k).xmm = s.xmm := by
  unfold shifted10
  split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem shifted9_regs (s : Cpu) (amount : Nat) :
    (shifted9 s amount).regs = (s.setReg .q .r9 (s.regs.get .r9 <<< amount)).regs := by
  unfold shifted9
  split <;> rfl

theorem shifted10_regs (s : Cpu) (amount : Nat) :
    (shifted10 s amount).regs = (s.setReg .q .r10 (s.regs.get .r10 <<< amount)).regs := by
  unfold shifted10
  split <;> rfl

@[simp] theorem shifted9_pc (s : Cpu) (amount : Nat) :
    (shifted9 s amount).rip = s.rip + 3 := by
  unfold shifted9
  split <;> rfl

@[simp] theorem shifted9_running (s : Cpu) (amount : Nat) :
    (shifted9 s amount).ms = s.ms := by
  unfold shifted9
  split <;> rfl

@[simp] theorem shifted9_memory (s : Cpu) (amount : Nat) :
    (shifted9 s amount).mem = s.mem := by
  unfold shifted9
  split <;> rfl

@[simp] theorem shifted10_pc (s : Cpu) (amount : Nat) :
    (shifted10 s amount).rip = s.rip + 3 := by
  unfold shifted10
  split <;> rfl

@[simp] theorem shifted10_running (s : Cpu) (amount : Nat) :
    (shifted10 s amount).ms = s.ms := by
  unfold shifted10
  split <;> rfl

@[simp] theorem shifted10_memory (s : Cpu) (amount : Nat) :
    (shifted10 s amount).mem = s.mem := by
  unfold shifted10
  split <;> rfl

end Libp2p.CtlExtensions.X86_64
