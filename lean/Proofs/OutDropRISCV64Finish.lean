import Proofs.OutDropRISCV64Publish

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

theorem finish (e : Entry c p s) (valid : accepts c.length c.count) (h : Resumed c p s t) :
    ∃ v, ClosedPath c p c.suffix t v ∧ ABI c p s v ∧ Result c p s v ∧ Unchanged c p s v := by
  obtain ⟨t22, branch⟩ := checkStatus e h.site h.status
  have at22 : AtSite c p s t22 22 := branch.active
  have sp22 : t22.regs.get? .x2 = some c.frameBase :=
    (branch.regs .x2 (by decide) (by decide)).trans h.stack
  have status22 : t22.regs.get? .x10 = some 0#64 :=
    (branch.regs .x10 (by decide) (by decide)).trans h.status
  let t23 := advanceRegister c.base 22 t22 .x5 c.state
  have word22 : mappedBytes (p.view t22) (c.slot 7) 8 = c.state := by
    rw [sameView p (show t22.mem = t.mem from branch.mem)]
    exact h.words 7 (by decide)
  have step22 : ClosedStep c p 22 t22 t23 := by
    refine ClosedStep.load e at22.stable at22.loaded 22 at22.pc .x5 _ id (by decide)
      (.Regidx 2) (.Regidx 5) 56 rfl c.frameBase (c.slot 7) rfl (.inr (.inr ⟨7,rfl⟩))
      (slotAligned e 7) word22 ⟨c.frame, by simp [Call.regions], slotSpan e.frameValid 7⟩
      (fun m eq => read2 m _ (read_prepared eq (by decide) sp22)) (fun _ => rfl) ?_
    exact observedLoad (dst := .Regidx 5) (imm := 56) rfl (read2 t22 _ sp22) rfl rfl
  have at23 : AtSite c p s t23 23 := at22.register _ _ rfl rfl
  have val23 : t23.regs.get? .x5 = some c.state := advancedReg _ (by decide)
  have sp23 : t23.regs.get? .x2 = some c.frameBase :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans sp22
  have rc23 : t23.regs.get? .x10 = some 0#64 :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans status22
  let t24 := advanceRegister c.base 23 t23 .x6 c.amount
  have word23 : mappedBytes (p.view t23) (c.slot 8) 8 = c.amount := by
    rw [sameView p (show t23.mem = t.mem from branch.mem)]
    exact h.words 8 (by decide)
  have step23 : ClosedStep c p 23 t23 t24 := by
    refine ClosedStep.load e at23.stable at23.loaded 23 at23.pc .x6 _ id (by decide)
      (.Regidx 2) (.Regidx 6) 64 rfl c.frameBase (c.slot 8) rfl (.inr (.inr ⟨8,rfl⟩))
      (slotAligned e 8) word23 ⟨c.frame, by simp [Call.regions], slotSpan e.frameValid 8⟩
      (fun m eq => read2 m _ (read_prepared eq (by decide) sp23)) (fun _ => rfl) ?_
    exact observedLoad (dst := .Regidx 6) (imm := 64) rfl (read2 t23 _ sp23) rfl rfl
  have at24 : AtSite c p s t24 24 := at23.register _ _ rfl rfl
  have val24 : t24.regs.get? .x6 = some c.amount := advancedReg _ (by decide)
  have sp24 : t24.regs.get? .x2 = some c.frameBase :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans sp23
  have rc24 : t24.regs.get? .x10 = some 0#64 :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans rc23
  have ptr : t24.regs.get? .x5 = some c.state :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans val23
  let t25 := storeAdvanced p c.base 24 t24 c.state c.amount
  have step24 : ClosedStep c p 24 t24 t25 := by
    refine ClosedStep.store e at24.stable at24.loaded 24 at24.pc (.Regidx 6) (.Regidx 5) 0 rfl
      c.state _ (BitVec.add_zero _) (.inl rfl) e.stateAligned _
      (fun m eq => read5 m _ (read_prepared eq (by decide) ptr))
      (fun m eq => read6 m _ (read_prepared eq (by decide) val24)) ?_
    exact observedStore (src := .Regidx 6) (imm := 0) rfl (read5 t24 _ ptr) (BitVec.add_zero _) rfl
  have at25 : AtSite c p s t25 25 := at24.store e _ _ (.inl rfl) rfl
  have mem25 : t25.mem = (patchWord t (p.physical c.state) c.amount).mem :=
    (stored_mem _ _).trans (VarintLength.RISCV64.patchWord_mem_congr t24 t _ _ branch.mem)
  have sp25 : t25.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans sp24
  have rc25 : t25.regs.get? .x10 = some 0#64 :=
    (stored_reg _ _ (by decide) (by decide)).trans rc24
  let t26 := advanceRegister c.base 25 t25 .x1 c.returnPC
  have word25 : mappedBytes (p.view t25) (c.slot 9) 8 = c.returnPC := by
    exact linkPreserved e h mem25
  have step25 : ClosedStep c p 25 t25 t26 := by
    refine ClosedStep.load e at25.stable at25.loaded 25 at25.pc .x1 _ id (by decide)
      (.Regidx 2) (.Regidx 1) 72 rfl c.frameBase (c.slot 9) rfl (.inr (.inr ⟨9,rfl⟩))
      (slotAligned e 9) word25 ⟨c.frame, by simp [Call.regions], slotSpan e.frameValid 9⟩
      (fun m eq => read2 m _ (read_prepared eq (by decide) sp25)) (fun _ => rfl) ?_
    exact observedLoad (dst := .Regidx 1) (imm := 72) rfl (read2 t25 _ sp25) rfl rfl
  have at26 : AtSite c p s t26 26 := at25.register _ _ rfl rfl
  have val26 : t26.regs.get? .x1 = some c.returnPC := advancedReg _ (by decide)
  have sp26 : t26.regs.get? .x2 = some c.frameBase :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans sp25
  have rc26 : t26.regs.get? .x10 = some 0#64 :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans rc25
  let t27 := advanceRegister c.base 26 t26 .x2 c.stack
  have step26 : ClosedStep c p 26 t26 t27 := by
    refine ClosedStep.writeRegister e at26.stable at26.loaded 26 at26.pc .x2 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) 80 c.frameBase
      (read2 m _ (read_prepared eq (by decide) sp26)) ?_
    change (wX_bits (.Regidx 2) (c.stack - 80#64 + 80#64)).run m = _
    rw [BitVec.sub_add_cancel]
    rfl
  have at27 : AtSite c p s t27 27 := at26.register _ _ rfl rfl
  have sp27 : t27.regs.get? .x2 = some c.stack := advancedReg _ (by decide)
  have link : t27.regs.get? .x1 = some c.returnPC :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans val26
  have rc27 : t27.regs.get? .x10 = some 0#64 :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans rc26
  let v := exit c.base 27 t27 c.returnPC
  have last : ClosedStep c p 27 t27 v := exitEdge e at27 (.inl rfl) link
  have stable : Stable p s v :=
    ((at27.stable.put .nextPC _ rfl).put .nextPC c.returnPC rfl).put .PC c.returnPC rfl
  have mem : v.mem = (patchWord t (p.physical c.state) c.amount).mem := mem25
  refine ⟨v, ?_, ⟨read_put _ _ _, ?_, ?_, stable⟩, published e valid h mem ?_, publishOutside e valid h mem⟩
  · simp only [Call.suffix, if_pos (show c.count ≤ c.length ∧ c.length ≤ capacity from valid)]
    exact register_chain branch.edge (register_chain step22 (register_chain step23
      (register_chain step24 (register_chain step25 (register_chain step26 (register_chain last (.done _)))))))
  · simpa (disch := decide) only [v, exit, prepare, read_put_other] using link
  · simpa (disch := decide) only [v, exit, prepare, read_put_other] using sp27
  · simpa (disch := decide) only [v, exit, prepare, read_put_other] using rc27

end Libp2p.OutDrop.RISCV64
