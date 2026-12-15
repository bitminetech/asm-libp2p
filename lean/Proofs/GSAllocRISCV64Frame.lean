import Proofs.GSAllocRISCV64Control
noncomputable section
namespace Libp2p.GSAlloc.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



abbrev Intact (c : Call) (p : Mapping) := Delta p c.owned

structure Before (c : Call) (p : Mapping) (s t : Machine) : Prop where
  intact : Intact c p s t
  used : loadWord p t (c.state+1976) = word c.q.used

theorem Before.same (h : Before c p s t) (eq : u.mem = t.mem) : Before c p s u :=
  ⟨h.intact.same eq,by rw [sameRead p eq,h.used]⟩

theorem writeSlot {i : Nat} (h : Slot c.q i) : c.writable (c.state+word i) :=
  .inr ⟨i,h,rfl⟩
theorem readSlot {i : Nat} (h : Slot c.q i) : c.readable (c.state+word i) 8 :=
  ⟨rfl,.inr ⟨i,h,rfl⟩⟩

theorem outputRead (e : Boundary c p s) {i : Nat} (h : Slot c.q i) (x : Word) :
    loadWord p (storeWord p s c.output x) (c.state+word i) = loadWord p s (c.state+word i) := by
  apply mapped_outside_word
  intro y hy z hz eq
  have ok : c.writable c.output := .inl rfl
  exact e.disjoint i h z hz y hy
    (e.injective _ _ (wordOwned e ok _ hz) (wordOwned e (writeSlot h) _ hy)
      ((e.contiguous _ ok z hz).trans eq.symm))

theorem afterOut (e : Boundary c p s) (x : Word) : Before c p s (storeWord p s c.output x) :=
  ⟨(Delta.refl _ _ _).word e (.inl rfl) (wordOwned e (.inl rfl)) x,
    (outputRead e (usageSlot e.valid) x).trans e.fields.used⟩

theorem Before.store (e : Boundary c p s) (h : Before c p s t)
    {i : Nat} (si : Slot c.q i) (ne : i ≠ 1976) (x : Word) :
    Before c p s (storeWord p t (c.state+word i) x) := by
  refine ⟨h.intact.word e (writeSlot si) (wordOwned e (writeSlot si)) x,Eq.trans ?_ h.used⟩
  apply mapped_outside_word
  intro y hy z hz eq
  have wi := writeSlot (c:=c) si
  have wj := writeSlot (c:=c) (usageSlot e.valid)
  exact apartWords e.valid si (usageSlot e.valid) ne c.state hz hy
    (e.injective _ _ (wordOwned e wi _ hz) (wordOwned e wj _ hy)
      ((e.contiguous _ wi z hz).trans eq.symm))

theorem sameWrites (p : Mapping) (a d : Word) (h : t.mem = u.mem) (xs : List Edit) :
    (applyEdits (storeWord p) a d t xs).mem = (applyEdits (storeWord p) a d u xs).mem := by
  induction xs generalizing t u with
  | nil => exact h
  | cons x xs ih => exact ih (storeEq h (x.1.elim d (fun i => a+word i)) x.2 p)

structure Loop (c : Call) (p : Mapping) (s t : Machine) (i : Fin 60) (k : Nat) (size : Word) : Prop where
  live : Live c p s t i
  state : t.regs.get? .x10 = some c.state
  req : t.regs.get? .x11 = some size
  ord : t.regs.get? .x13 = some (word k)
  width : t.regs.get? .x14 = some (word (2^k))
  hd : t.regs.get? .x15 = some (c.state+word (head k))
  cap : t.regs.get? .x16 = some (word c.q.capacity)

structure Sizing (c : Call) (p : Mapping) (s t : Machine) (k : Nat) : Prop extends
    Loop c p s t 6 k (word c.q.bytes) where
  dst : t.regs.get? .x12 = some c.output
  mem : t.mem = s.mem

structure Seeking (c : Call) (p : Mapping) (s t : Machine) (j k : Nat) : Prop extends
    Loop c p s t 15 k (word (2^j)) where
  dst : t.regs.get? .x12 = some c.output
  nil : t.regs.get? .x7 = some nilLink
  mem : t.mem = s.mem

structure Selected (c : Call) (p : Mapping) (s t : Machine) (j k pos : Nat) : Prop extends
    Loop c p s t 33 k (word (2^j)) where
  posReg : t.regs.get? .x17 = some (word pos)
  blk : t.regs.get? .x5 = some (c.state+word (c.q.start+pos))
  nil : t.regs.get? .x7 = some nilLink
  dst : t.regs.get? .x12 = some c.output
  before : Before c p s t

structure Splitting (c : Call) (p : Mapping) (s t : Machine) (j k pos : Nat) : Prop extends
    Loop c p s t 37 k (word (2^j)) where
  posReg : t.regs.get? .x17 = some (word pos)
  blk : t.regs.get? .x5 = some (c.state+word (c.q.start+pos))
  nil : t.regs.get? .x7 = some nilLink
  before : Before c p s t

def Done (c : Call) (p : Mapping) (s t : Machine) :=
  Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x10 = some 0#64 ∧ Intact c p s t

theorem success50 (e : Boundary c p s) {m : Machine} (l : Live c p s t 55) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t [event c.base 55,event c.base 56] u ∧ Final c p s u 0 m := by
  let x := advanceRegister c.base 55 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 55 t) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=56) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 55) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (lx.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 56 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 56 x) c.caller (sequentialTarget c.base 56)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 56) x (returns 56 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  refine ⟨_,edge (last (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)


theorem success53 (e : Boundary c p s) {m : Machine} (l : Live c p s t 58) (mem : t.mem = m.mem) :
    ∃ u, Segment c.base c.caller t [event c.base 58,event c.base 59] u ∧ Final c p s u 0 m := by
  let x := advanceRegister c.base 58 t .x10 0#64
  have ex := Observed.RISCV64.execute_addi (prepared c.base 58 t) _ (.Regidx 0) (.Regidx 10) 0 0 rfl (put10 _ _)
  obtain ⟨h,lx⟩ := l.writeReg (j:=59) e .x10 0#64 rfl (by decide) rfl ex
  have edge : Recorded c (event c.base 58) t x := h.recorded rfl
  have link : x.regs.get? .x1 = some c.caller := (lx.stable.registers .x1 rfl).trans e.returnPtr
  have prep : Stable p s (prepared c.base 59 x) := lx.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 59 x) c.caller (sequentialTarget c.base 59)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  have last : Recorded c (event c.base 59) x (returns 59 c.base c.caller x) :=
    Edge.recorded (lx.step e ret (read_put _ _ _)) rfl
  refine ⟨_,edge (last (.done _)),(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,mem⟩
  rw [returns,read_put_other _ _ _ _ (by decide),read_put_other _ _ _ _ (by decide),prepare_read (by decide)]
  exact advance_known _ _ _ _ _ (by decide)



end Libp2p.GSAlloc.RISCV64
