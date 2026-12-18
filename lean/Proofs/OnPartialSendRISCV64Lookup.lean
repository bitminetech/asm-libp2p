import Proofs.TopicFindRISCV64Equal
import Proofs.OnPartialSendRISCV64Ready
noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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



theorem lookup (e : Boundary c p s) (good : approved c.q) (nz : msg c.q ≠ 0)
    (l30 : Live c p s t 30) (mem : t.mem = (cached c p s).mem)
    (sp : t.regs.get? .x2 = some c.frame) (state : t.regs.get? .x10 = some c.state) (input : t.regs.get? .x11 = some c.request) :
    ∃ u v recd, Segment c.base c.caller t (findPath c) u ∧ Piece c p u v .find recd ∧
      Live c p s v 32 ∧ v.mem = (located c p s).mem ∧ v.regs.get? .x2 = some c.frame := by
  let m30 := t
  have src30 : m30.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m30,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  have ex30 := Observed.RISCV64.execute_addi (prepared c.base 30 m30) _ (.Regidx 2) (.Regidx 12) 48 _
    (read_x2 _ _ ((prepare_read (by decide)).trans src30)) (put12 _ _)
  let m31 := advanceRegister c.base 30 m30 .x12 (c.frame+48)
  obtain ⟨h30,l31⟩ := l30.writeReg (j:=31) e .x12 (c.frame+48) rfl (by decide) rfl ex30
  have r30 : Recorded c (event c.base 30) m30 m31 := h30.recorded rfl
  let m32 := enterFind c.base m31
  obtain ⟨h31,stable⟩ := transferFind e l31
  have r31 : Recorded c (event c.base 31) m31 m32 := h31.recorded rfl
  have atCall : Args c m32 (c.base-16816) (c.base+128) c.request := by
    refine ⟨read_put _ _ _,?_,?_,?_,?_⟩
    · unfold m32; rw [enterFind,read_put_other _ _ _ _ (by decide),read_put,linkFind]
    all_goals simp (disch := decide) only [m32,m31,m30,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  have out : m32.regs.get? .x12 = some (c.frame+48) := by
    simp (disch := decide) only [m32,m31,m30,advance_other,advance_known,store_other,proceeded,redirected,go_other,enterFind_other,enterSend_other,sp,state,input,BitVec.add_zero] <;> rfl
  have mm : m32.mem = (cached c p s).mem := mem
  have ent := e.findEntry good nz m32 stable atCall out mm
  obtain ⟨v,run,sy,_,_,vm⟩ := TopicFind.RISCV64.callPresent ent
  have sy' : Stable p m32 v := by
    refine ⟨?_,sy.tags,sy.effects,sy.cycles,sy.choices,sy.memory⟩
    intro i hi
    apply sy.registers
    cases i <;> first | rfl | contradiction
  have pc : v.regs.get? .PC = some (c.base+128) := by
    have ends {base stop : Address} {s t : Machine} {trace : List TopicFind.RISCV64.Observation}
        (r : TopicFind.RISCV64.FirstReturn base stop s trace t) : t.regs.get? .PC = some stop := by
      induction r with
      | done _ returned => exact returned
      | next _ _ _ _ _ _ _ _ ih => exact ih
    exact ends run.serial
  have mv : v.mem = (located c p s).mem := vm.trans (storeEq mm (c.frame+48) (topic c.q) p)
  exact ⟨m32,v,_,r30 (r31 (.done _)),⟨ent,run.serial,rfl⟩,
    ⟨stable.trans sy',keepImage e ((ownedChange e (rest (locatedTail e))).same mv) (fun _ a => a),pc⟩,
    mv,(sy.registers .x2 rfl).trans atCall.2.2.1⟩

end Libp2p.OnPartialSend.RISCV64
