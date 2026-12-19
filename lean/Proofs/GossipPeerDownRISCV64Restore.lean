import Proofs.GossipPeerDownRISCV64Advance
noncomputable section
namespace Libp2p.GossipPeerDown.RISCV64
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

variable {cell topic count : Word}

theorem finish (e : Boundary c p s) (l55 : Live c p s t 55)
    (sp : t.regs.get? .x2 = some c.frame) (slots : Slots c p t cell topic count) :
    ∃ u, Segment c.base c.caller t (restore c) u ∧ ABI c p s u ∧
      u.regs.get? .x10 = some 0 ∧ u.mem = t.mem ∧ controls u = controls t := by
  let m55 := t
  have ex55 := BehaviourPenalty.RISCV64.execute_immediate (prepared c.base 55 m55) _ (.Regidx 0) (.Regidx 10) .ADDI (0#64) 0
    rfl (put10 _ _)
  let m56 := advanceRegister c.base 55 m55 .x10 (0)
  obtain ⟨h55,l56⟩ := l55.writeReg (j:=56) e .x10 (0) rfl (by decide) rfl ex55
  have r55 : Recorded c (event c.base 55) m55 m56 := h55.recorded rfl
  have p56_2 : m56.regs.get? .x2 = some (c.frame) := by
    simp (disch := decide) only [m56,m55,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have ok56 : c.readable (c.frame+56) 8 := (canRead (.inl (.inr (.inr (.inr (.inr (.inr rfl)))))))
  have value56 : loadWord p m56 (c.frame+56) = c.caller := by
    exact slots.link
  let m57 := advanceRegister c.base 56 m56 .x1 (c.caller)
  obtain ⟨h56,l57⟩ := l56.load (j:=57) (ptr:=c.frame) (a:=c.frame+56) (word:=c.caller) e
    (.Regidx 2) (.Regidx 1) 56 .x1 id rfl ok56 (e.aligned _ ok56) rfl
    (read_x2 _ _ ((prepare_read (by decide)).trans p56_2)) value56 write_x1 rfl (by decide) rfl
  have r56 : Recorded c (event c.base 56 (some (c.frame+56,8))) m56 m57 := by
    apply h56.recorded
    change event c.base 56 ((m56.regs.get? .x2).map fun a => (a+56#64,8)) = _
    rw [p56_2]; rfl
  have p57_2 : m57.regs.get? .x2 = some c.frame := by
    simp (disch := decide) only [m57,m56,m55,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p57_1 : m57.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [m57,m56,m55,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have p57_10 : m57.regs.get? .x10 = some 0 := by
    simp (disch := decide) only [m57,m56,m55,advance_known,advance_other,store_other,redirected,proceeded,sp]
  have stack : (prepared c.base 57 m57).regs.get? .x2 = some c.frame :=
    (prepare_read (by decide : Register.x2 ≠ .nextPC)).trans p57_2
  have ex := execute_stack_adjust (prepared c.base 57 m57) c.frame 64#12 stack
  have eq : c.frame + (64#12).signExtend 64 = c.stack := by
    change c.stack - 64 + 64 = c.stack
    rw [BitVec.sub_add_cancel]
  rw [eq] at ex
  let w := advanceRegister c.base 57 m57 .x2 c.stack
  obtain ⟨h,l'⟩ := l57.writeReg (j:=58) e .x2 c.stack rfl (by decide) rfl ex
  have r : Recorded c (event c.base 57) m57 w := h.recorded rfl
  have link' : w.regs.get? .x1 = some c.caller := by
    simp (disch := decide) only [w,advance_other,p57_1]
  have prep : Stable p s (prepared c.base 58 w) := l'.stable.put .nextPC _ rfl
  have ret := execute_saved_return (prepared c.base 58 w) c.caller (sequentialTarget c.base 58)
    (by rw [prepare_read (by decide)]; exact link') (read_put _ _ _) e.returnEven
    (e.profile _ prep).1 (e.profile _ prep).2
  let u := returns c.base c.caller w
  have last : Recorded c (event c.base 58) w u := Edge.recorded (l'.step e ret (read_put _ _ _)) rfl

  refine ⟨u,r55 (r56 (r (last (.done _)))),
    ⟨(prep.put .nextPC _ rfl).put .PC _ rfl,read_put _ _ _,?_,?_⟩,?_,rfl,?_⟩
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_known]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p57_1]
  · simp (disch := decide) only [u,returns,read_put_other,prepare_read,w,advance_other,p57_10]
  · simp (disch := decide) only [controls,u,returns,read_put_other,prepare_read,w,advance_other,
      m57,m56,m55]

end Libp2p.GossipPeerDown.RISCV64
