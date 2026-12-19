import Proofs.MeshRemoveRISCV64Delta
noncomputable section
namespace Libp2p.MeshRemove.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem layout (i : Fin 16) : (siteAt i).offset = i.val*4 := by
  revert i; decide +kernel

variable {i : Fin 16}
structure At (c : Call) (p : Mapping) (s t : Machine) (i : Fin 16) (m : Machine) (f : Controls) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  mem : t.mem = m.mem
  ctl : controls t = f


def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+24) c.caller
def locals (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (storeWord p (saved c p s) c.frame c.cell) (c.frame+8) c.topic

def prologue (c : Call) := [event c.base 0,event c.base 1 (some (c.frame+24,8))]

theorem beginCall (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (prologue c) u ∧ At c p s u 2 (saved c p s) (controls s) ∧
      u.regs.get? .x10 = some c.cell ∧ u.regs.get? .x11 = some c.topic ∧
      u.regs.get? .x12 = some c.time ∧ u.regs.get? .x13 = some c.scoring := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    rw [sitePC,layout];simpa using e.pc
  have l : Live c p s s 0 := ⟨Stable.refl p s,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-32#12) input
  have adjust : c.stack + (-32#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg];rfl
  rw [adjust] at ex
  let m := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨h,l1⟩ := l.writeReg (j:=1) e .x2 c.frame rfl (by decide) rfl ex
  have r : Recorded c (event c.base 0) s m := h.recorded rfl
  have sp : m.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have link : m.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m,advance_other,e.returnPtr]
  have ok : c.writable (c.frame+24) := .inl (.inr (.inr rfl))
  let u := storeAdvanced p c.base 1 m (c.frame+24) c.caller
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (word:=c.caller) (ptr:=c.frame) (a:=c.frame+24) e
    (.Regidx 1) (.Regidx 2) 24 rfl ok (alignWrite e ok) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) (read_x1 _ _ ((prepare_read (by decide)).trans link)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+24,8))) m u := by
    apply h1.recorded
    change event c.base 1 ((m.regs.get? .x2).map fun a => (a+24#64,8)) = _
    rw [sp];rfl
  refine ⟨u,r (r1 (.done _)),⟨l2,?_,rfl,?_⟩,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,u,m,advance_known,advance_other,store_other,
    e.cellPtr,e.topicPtr,e.timePtr,e.scoringPtr]

def childPC (b : Address) := b+21200
def enterChild (base : Address) (s : Machine) : Machine :=
  put (put (put (prepared base 4 s) .nextPC (childPC base)) .x1
    (sequentialTarget base 4)) .PC (childPC base)

theorem transferChild (e : Boundary c p s) (l : Live c p s t 4) :
    Edge c 4 t (enterChild c.base t) ∧ Stable p s (enterChild c.base t) := by
  have prep : Stable p s (prepared c.base 4 t) := l.stable.put .nextPC _ rfl
  have current : (prepared c.base 4 t).regs.get? .PC = some (sitePC c.base 4) := by
    rw [prepare_read (by decide)]; exact l.pc
  have dest : sitePC c.base 4 + (21184#21).signExtend 64 = childPC c.base := by
    change c.base + 16#64 + (21184#21).signExtend 64 = c.base + 21200
    rw [BitVec.add_assoc]; rfl
  have even : Sail.BitVec.access (sitePC c.base 4 + (21184#21).signExtend 64) 0 = 0#1 := by
    rw [dest]
    have z := VarintLength.RISCV64.aligned_offset _ e.even 21200 (by decide)
    exact z
  have ex := execute_call (prepared c.base 4 t) (sitePC c.base 4) (sequentialTarget c.base 4)
    (21184#21) current (read_put _ _ _) even (e.profile _ prep).1
  rw [dest] at ex
  refine ⟨l.step e ex ?_,((prep.put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl⟩
  rw [read_put_other _ _ _ _ (by decide)]
  exact read_put _ _ _

theorem linkChild (b : Address) : sequentialTarget b 4 = b+20 := by
  change b + 16#64 + 4#64 = b + 20#64
  rw [BitVec.add_assoc]; rfl

theorem enterChild_other (b : Address) (s : Machine) (r : Register)
    (pc : r ≠ .PC) (next : r ≠ .nextPC) (ra : r ≠ .x1) :
    (enterChild b s).regs.get? r = s.regs.get? r := by
  rw [enterChild,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ next]
  exact prepare_read next




end Libp2p.MeshRemove.RISCV64
