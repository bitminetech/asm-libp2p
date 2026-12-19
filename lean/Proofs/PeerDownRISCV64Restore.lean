import Proofs.PeerDownRISCV64Retain
import Proofs.PeerDownRISCV64Release
noncomputable section
namespace Libp2p.PeerDown.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem finish (e : Boundary c p s) (l71 : Live c p s t 71)
    (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t ) :
    ∃ u, Segment c.base c.caller t (restore c) u ∧ ABI c p s u ∧
      u.regs.get? .x10 = some 0 ∧ u.mem = t.mem ∧ controls u = controls t := by
  let m71 := t
  have ex71 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 71 m71) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  let m72 := advanceRegister c.base 71 m71 .x10 (0)
  obtain ⟨h71,l72⟩ := l71.writeReg (j:=72) e .x10 (0) rfl (by decide) rfl ex71
  have r71 : Recorded c (event c.base 71) m71 m72 := h71.recorded rfl
  have p72_2 : m72.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m72,m71,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok72 : c.readable (c.frame+88) 8 := canRead (.inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))))))
  have value72 : loadWord p m72 (c.frame+88) = c.caller := by
    exact slots.link
  let m73 := advanceRegister c.base 72 m72 .x1 (c.caller)
  obtain ⟨h72,l73⟩ := l72.load (j:=73) (ptr:=c.frame) (a:=c.frame+88) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 88 .x1 id rfl ok72 (e.aligned _ ok72) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p72_2)) value72 write_x1 rfl (by decide) rfl
  have r72 : Recorded c (event c.base 72 (some (c.frame+88,8))) m72 m73 := by
    apply h72.recorded
    change event c.base 72 ((m72.regs.get? .x2).map fun a => (a+88#64,8)) = _
    rw [p72_2]; rfl
  have p73_2 : m73.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m73,m72,m71,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p73_1 : m73.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m73,m72,m71,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p73_10 : m73.regs.get? .x10 = some 0 := by
    simp (disch := decide) only [m73,m72,m71,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 73 m73).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p73_2
  have ex := execute_stack_adjust (prepared c.base 73 m73) c.frame 96#12 stack
  have eq : c.frame + (96#12).signExtend 64 = c.stack := by
    change c.stack - 96 + 96 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 73 m73 .x2 c.stack
  obtain ⟨h,l'⟩ := l73.writeReg (j:=74) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 73) m73 w := h.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p73_1]
  have prep : Stable p s (prepared c.base 74 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 74 w) c.caller (sequentialTarget c.base 74)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 74) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r71 (r72 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,rfl,?_⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p73_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p73_10]
  · simp (disch := decide) only [controls,u,returns,read_put_other,prepare_read,w,advance_other,
      m73,m72,m71]

end Libp2p.PeerDown.RISCV64
