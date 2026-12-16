import Proofs.ScoreDeliveryRISCV64Mesh
import Proofs.ScoreDeliveryRISCV64Absent
import Proofs.ScoreDeliveryRISCV64Empty
import Proofs.ScoreDeliveryRISCV64Disabled
import Requirements.ScoreDeliveryRISCV64Equal
noncomputable section
namespace Libp2p.ScoreDelivery.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



variable {m : Machine} {a cap mask old x : Word} {f : Controls}

theorem restore (e : Boundary c p s) (h : StateAt c p s t 76 m f mask) :
    ∃ u, Segment c.base c.caller t (epilogue c) u ∧ ABI c p s u ∧
      Frame c p m u ∧ u.regs.get? .x10 = some 0 ∧ controls u = f := by
  obtain ⟨l76,sp,mem,ctl,slots⟩ := h
  let m76 := t
  have ptr76 : m76.regs.get? .x2 = some (c.frame) := by
    exact sp
  have ok76 : c.readable (c.frame) 8 := (canRead (.inl (.inl rfl)))
  have value76 : loadWord p m76 (c.frame) = c.caller := by
    exact slots.1
  let m77 := advanceRegister c.base 76 m76 .x1 (c.caller)
  obtain ⟨h76,l77⟩ := l76.load (j:=77) (word:=c.caller) (ptr:=c.frame) (a:=c.frame) e
    (.Regidx 2) (.Regidx 1) 0 .x1 id rfl ok76 (alignRead e ok76) (BitVec.add_zero _)
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr76)) value76 write_x1 rfl (by decide) rfl
  have r76 : Recorded c (event c.base 76 (some (c.frame,8))) m76 m77 := by
    apply h76.recorded
    change event c.base 76 ((m76.regs.get? .x2).map (fun x => (x + 0#64,8))) = _
    rw [ptr76]; simp

  have stack : (prepared c.base 77 m77).regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [prepare_read,m77,m76,advance_other,sp]
  have ex77 := execute_stack_adjust (prepared c.base 77 m77) c.frame 64#12 stack
  have eq : c.frame + (64#12).signExtend 64 = c.stack := by
    change c.stack - 64 + 64 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex77
  let m78 := advanceRegister c.base 77 m77 .x2 c.stack
  obtain ⟨h77,l78⟩ := l77.writeReg (j:=78) e .x2 c.stack rfl (by decide) rfl ex77
  have r77 : Recorded c (event c.base 77) m77 m78 := h77.recorded rfl
  let m79 := advanceRegister c.base 78 m78 .x10 (0#64)
  have ex78 := Observed.RISCV64.execute_addi (prepared c.base 78 m78)
    _ (.Regidx 0) (.Regidx 10) (0) (0)
    rfl (put10 _ _)
  obtain ⟨h78,l79⟩ := l78.writeReg (j:=79) e .x10 (0#64) rfl (by decide) rfl ex78
  have r78 : Recorded c (event c.base 78) m78 m79 := h78.recorded rfl

  have link : m79.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m79,m78,m77,advance_other,advance_known]
  have prep : Stable p s (prepared c.base 79 m79) := l79.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 79 m79) c.caller (sequentialTarget c.base 79)
    (by rw [prepare_read (by decide)]; exact link) (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let u := returnsAt 79 c.base c.caller m79
  have last : Recorded c (event c.base 79) m79 u := Edge.recorded (l79.step e ret (read_put _ _ _)) rfl
  refine ⟨u,r76 (r77 (r78 (last (.done _)))),⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,
    mem.same rfl,?_,?_⟩
  all_goals simp (disch := decide) only [controls,u,returnsAt,read_put_other,prepare_read,m79,m78,m77,m76,advance_other,advance_known] <;> first | exact ctl | rfl

theorem skip (e : Boundary c p s) (h : ¬active c.q) :
    ∃ v, Segment c.base c.caller s (visits c) v ∧ Final c p s v 0 s := by
  by_cases he : enabled c.q
  case neg =>
    obtain ⟨_,first,l,m,sp,ra,fc⟩ := disabled e he
    obtain ⟨_,exit,out⟩ := success e l m sp ra fc
    exact ⟨_,by simpa [visits,route,he] using first.append exit,out⟩
  by_cases hu : occupied c.q
  case neg =>
    obtain ⟨_,first,l,m,sp,ra,fc⟩ := empty e he hu
    obtain ⟨_,exit,out⟩ := success e l m sp ra fc
    exact ⟨_,by simpa [visits,route,he,hu] using first.append exit,out⟩
  have hf : ¬configured c.q := fun x => h ((outcome c.q).mpr ⟨he,hu,x⟩)
  obtain ⟨_,first,l,m,sp,ra,fc⟩ := absent e he hu hf
  obtain ⟨_,exit,out⟩ := success e l m sp ra fc
  exact ⟨_,by simpa [visits,route,he,hu,hf] using first.append exit,out⟩


end Libp2p.ScoreDelivery.RISCV64
