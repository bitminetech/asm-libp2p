import Requirements.ScoreMeshLeaveRISCV64Equal
import Proofs.ScoreMeshLeaveRISCV64Stage
import Proofs.ScoreMeshLeaveRISCV64Restore

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_saved_return)
open ConnHandle.RISCV64 (read_x1 read_x2)
set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

def prologue (c : Call) := [event c.base 0,event c.base 1 (some (c.frame+40,8))]
def epilogue (c : Call) := restoreTrace c ++ [event c.base 157,event c.base 158]

theorem beginCall (e : Boundary c p s) :
    ∃ u, Segment c.base c.caller s (prologue c) u ∧ At c p s u 2 (saved c p s) (controls s) ∧
      u.regs.get? .x10 = some c.cell ∧ u.regs.get? .x11 = some c.topic ∧
      u.regs.get? .x12 = some c.time ∧ u.regs.get? .x13 = some c.scoring := by
  have entry : s.regs.get? .PC = some (sitePC c.base 0) := by
    rw [sitePC,layout];simpa using e.pc
  have l : Live c p s s 0 := ⟨Stable.refl p s,e.image,entry⟩
  have input : (prepared c.base 0 s).regs.get? .x2 = some c.stack :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans e.stackPtr
  have ex := execute_stack_adjust (prepared c.base 0 s) c.stack (-48#12) input
  have adjust : c.stack + (-48#12).signExtend 64 = c.frame := by
    rw [Call.frame,BitVec.sub_eq_add_neg];rfl
  rw [adjust] at ex
  let m := advanceRegister c.base 0 s .x2 c.frame
  obtain ⟨h,l1⟩ := l.writeReg (j:=1) e .x2 c.frame rfl (by decide) rfl ex
  have r : Recorded c (event c.base 0) s m := h.recorded rfl
  have sp : m.regs.get? .x2 = some c.frame := advance_known _ _ _ _ _ (by decide)
  have link : m.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m,advance_other,e.returnPtr]
  have ok : c.writable (c.frame+40) := .inl (.inr (.inr (.inr (.inr rfl))))
  let u := storeAdvanced p c.base 1 m (c.frame+40) c.caller
  obtain ⟨h1,l2⟩ := l1.store (j:=2) (word:=c.caller) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 1) (.Regidx 2) 40 rfl ok (alignWrite e ok) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans sp)) (read_x1 _ _ ((prepare_read (by decide)).trans link)) rfl
  have r1 : Recorded c (event c.base 1 (some (c.frame+40,8))) m u := by
    apply h1.recorded
    change event c.base 1 ((m.regs.get? .x2).map fun a => (a+40#64,8)) = _
    rw [sp];rfl
  refine ⟨u,r (r1 (.done _)),⟨l2,?_,rfl,?_⟩,?_,?_,?_,?_⟩
  all_goals simp (disch := decide) only [controls,u,m,advance_known,advance_other,store_other,
    e.cellPtr,e.topicPtr,e.timePtr,e.scoringPtr]

theorem finishCall (e : Boundary c p s) {m : Machine} {f : Controls}
    (link : loadWord p m (c.frame+40) = c.caller) (atExit : At c p s t 155 m f) :
    ∃ u, Segment c.base c.caller t (epilogue c) u ∧ ABI c p s u ∧
      u.mem = m.mem ∧ u.regs.get? .x10 = some 0 ∧ controls u = f := by
  obtain ⟨v,init,⟨l,sp,mem,ctl⟩,ra,zero⟩ := restore e link atExit
  have stack : (prepared c.base 157 v).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans sp
  have ex := execute_stack_adjust (prepared c.base 157 v) c.frame 48#12 stack
  have eq : c.frame + (48#12).signExtend 64 = c.stack := by
    change c.stack - 48 + 48 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 157 v .x2 c.stack
  obtain ⟨h,l'⟩ := l.writeReg (j:=158) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 157) v w := h.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,ra]
  have prep : Stable p s (prepared c.base 158 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 158 w) c.caller (sequentialTarget c.base 158)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 158) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl
  refine ⟨u,init.append (r (last (.done _))),⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,
    mem,?_,?_⟩
  all_goals simp (disch := decide) only [controls,u,returns,read_put_other,prepare_read,w,
    advance_other,advance_known,zero,ra] <;> first | exact ctl | rfl

end Libp2p.ScoreMeshLeave.RISCV64
