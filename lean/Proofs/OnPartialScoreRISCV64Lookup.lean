import Proofs.TopicFindRISCV64Equal
import Proofs.OnPartialScoreRISCV64Check
noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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



theorem lookup (e : Boundary c p s) (good : connected c.q)
    (l20 : Live c p s t 20) (armed : Ready s t) (mem : t.mem = (spills c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (st : t.regs.get? .x10 = some c.state)
    (a : t.regs.get? .x11 = some c.request) (ix : t.regs.get? .x14 = some (peer c.q)) :
    ∃ u v recd, Segment c.base c.caller t (findPath c) u ∧ Piece c p u v .find recd ∧
      Live c p s v 23 ∧ Ready s v ∧ v.mem = (located c p s).mem ∧
      v.regs.get? .x2 = some c.frame := by
  let m20 := t
  have ptr20 : m20.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,ix,BitVec.add_zero]
  have val20 : m20.regs.get? .x14 = some (peer c.q) := by
    simp (disch := decide) only [m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,ix,BitVec.add_zero]
  let m21 := storeAdvanced p c.base 20 m20 (c.frame+40) (peer c.q)
  obtain ⟨h20,l21⟩ := l20.store (j:=21) (word:=peer c.q) (ptr:=c.frame) (a:=c.frame+40) e
    (.Regidx 14) (.Regidx 2) 40 rfl (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40)) (alignWrite e (.inl (.inr (.inr (.inr (.inr (.inl rfl))))) : c.writable (c.frame+40))) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans ptr20))
    (reg14 _ _ ((prepare_read (by decide)).trans val20)) rfl
  have r20 : Recorded c (event c.base 20 (some (c.frame+40,8))) m20 m21 := by
    apply h20.recorded
    change event c.base 20 ((m20.regs.get? .x2).map (fun y => (y + (40#64),8))) = _
    rw [ptr20]; rfl
  have src21 : m21.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,ix,BitVec.add_zero]
  have ex21 := Observed.RISCV64.execute_addi (prepared c.base 21 m21) _ (.Regidx 2) (.Regidx 12) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src21)) (put12 _ _)
  let m22 := advanceRegister c.base 21 m21 .x12 (c.frame+48)
  obtain ⟨h21,l22⟩ := l21.writeReg (j:=22) e .x12 (c.frame+48) rfl (by decide) rfl ex21
  have r21 : Recorded c (event c.base 21) m21 m22 := h21.recorded rfl
  have a21 : Ready s m21 := armed.store _ _ _ _ _
  have a22 : Ready s m22 := a21.advance _ _ _ _ rfl
  let m23 := enterFind c.base m22
  obtain ⟨h22,stable⟩ := transferFind e l22
  have r22 : Recorded c (event c.base 22) m22 m23 := h22.recorded rfl
  have atCall : Args c m23 (c.base-32016) (c.base+92) c.request := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m23; rw [enterFind,read_put_other _ _ _ _ (by decide),read_put,linkFind]
    all_goals simp (disch := decide) only [m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,ix,BitVec.add_zero]
  have armed' : Ready s m23 :=
    (((a22.set .nextPC _ rfl).set .nextPC _ rfl).set .x1 _ rfl).set .PC _ rfl
  have out : m23.regs.get? .x12 = some (c.frame+48) := by
    simp (disch := decide) only [m23,m22,m21,m20,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterDelivery_other,enterInvalid_other,sp,st,a,ix,BitVec.add_zero]
  have mm : m23.mem = (indexed c p s).mem := storeEq mem (c.frame+40) (peer c.q) p
  have ent := e.findEntry good m23 stable armed'.fp armed'.gprs atCall out mm
  obtain ⟨v,run,sy,present,_,vm⟩ := TopicFind.RISCV64.callPresent ent
  have sy' : Stable p m23 v := by
    refine ⟨?_,sy.tags,sy.effects,sy.cycles,sy.choices,sy.memory,?_⟩
    · intro i hi _ _
      apply sy.registers
      cases i <;> first | rfl | contradiction
    · rw [sy.registers .fcsr rfl,sy.registers .mstatus rfl]
      exact .same _ _
  have ready' : Ready s v := by
    refine ⟨?_,fun i => present _ (armed'.gprs i)⟩
    unfold controls ScoreDelivery.RISCV64.controls
    rw [sy.registers .fcsr rfl,sy.registers .mstatus rfl]
    exact armed'.fp
  have pc : v.regs.get? .PC = some (c.base+92) := by
    have ends {base stop : Address} {s t : Machine} {trace : List TopicFind.RISCV64.Observation}
        (r : TopicFind.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
      induction r with
      | done _ returned => exact returned
      | next _ _ _ _ _ _ _ _ ih => exact ih
    exact ends run.serial
  have mv : v.mem = (located c p s).mem := vm.trans (storeEq mm (c.frame+48) (topic c.q) p)
  exact ⟨m23,v,_,r20 (r21 (r22 (.done _))),⟨ent,run.serial,rfl⟩,
    ⟨stable.thenUnchanged sy' armed'.fp,keepImage e ((ownedChange e (locatedRest e)).same mv) (fun _ a => a),pc⟩,
    ready',mv,(sy.registers .x2 rfl).trans atCall.2.2.1⟩

end Libp2p.OnPartialScore.RISCV64
