import Proofs.PeerDownRISCV64Action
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




theorem accepted (e : Boundary c p s) (h : Live c p s t 16)
    (sp : t.regs.get? .x2 = some c.frame) (status : t.regs.get? .x10 = some 0) :
    ∃ u, Segment c.base c.caller t (acceptedEvents c) u ∧ Live c p s u 17 ∧
      u.mem = t.mem ∧ controls u = controls t ∧ u.regs.get? .x2 = some c.frame := by
  have run := (stepBranch (j:=41) (k:=17) e h 100 (.Regidx 10) (.Regidx 0)
    .BNE 0 0#64 rfl rfl rfl (reg10 _ _ ((prepare_read (by decide)).trans status)) rfl).1
  have cond : BehaviourPenalty.RISCV64.branchTaken .BNE (0) 0#64 = false := by decide
  rw [cond,if_neg (by decide)] at run
  obtain ⟨edge,live⟩ := h.fall (j:=17) e rfl run
  refine ⟨_,edge.recorded (data:=none) rfl (.done _),live,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [controls,redirected,proceeded,sp]

theorem skipped (e : Boundary c p s) (h : Live c p s t 16)
    (sp : t.regs.get? .x2 = some c.frame) (status : t.regs.get? .x10 = some 1) :
    ∃ u, Segment c.base c.caller t (skippedEvents c) u ∧ Live c p s u 41 ∧
      u.mem = t.mem ∧ controls u = controls t ∧ u.regs.get? .x2 = some c.frame := by
  have run := (stepBranch (j:=41) (k:=17) e h 100 (.Regidx 10) (.Regidx 0)
    .BNE 1 0#64 rfl rfl rfl (reg10 _ _ ((prepare_read (by decide)).trans status)) rfl).1
  have cond : BehaviourPenalty.RISCV64.branchTaken .BNE (1) 0#64 = true := by decide
  rw [cond,if_pos rfl] at run
  obtain ⟨edge,live⟩ := h.taken (j:=41) e run
  refine ⟨_,edge.recorded (data:=none) rfl (.done _),live,rfl,?_,?_⟩
  all_goals simp (disch := decide) only [controls,redirected,proceeded,sp]

end Libp2p.PeerDown.RISCV64
