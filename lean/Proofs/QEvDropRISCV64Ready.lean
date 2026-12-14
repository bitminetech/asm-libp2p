import Proofs.QEvDropRISCV64Stage

noncomputable section

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open QEvent.RISCV64 (Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 33}

structure Ready (c : Call) (p : Placement) (s t : Machine) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  saved : Saved c p s t [5,4,3,2,1,0]
  pc : t.regs.get? .PC = some (callee c.base)
  link : t.regs.get? .x1 = some (resume c.base)
  stack : t.regs.get? .x2 = some c.frameBase
  descriptor : t.regs.get? .x10 = some (c.slot 0)
  source : t.regs.get? .x11 = some (c.slot 48)
  dest : t.regs.get? .x12 = some c.events


theorem prepared (e : Entry c p s) (h : Stage c p s t20) :
    ∃ u, ClosedRun c p t20 (((prepareTrace c).drop 7).map Sum.inl) u ∧ Ready c p s u := by
  have at20 := h.site
  have save20 := h.saved
  have aligned := frame_aligned e.stackAligned e.stackFits
  let t21 := advanceRegister c.base 20 t20 .x5 262144#64
  have step20 : ClosedStep c p 20 (wrapperEvent c 20) t20 t21 := by
    refine ClosedStep.writeRegister e at20.stable at20.loaded 20 at20.pc .x5 _ (by decide) rfl ?_
    intro m _
    exact ShellSize.RISCV64.execute_lui m (.Regidx 5) 64 _ rfl
  have at21 : AtSite c p s t21 21 := at20.register _ _ rfl rfl
  have save21 : Saved c p s t21 [1, 0] := save20.transfer rfl
  have r2_21 : t21.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.stack
  have r12_21 : t21.regs.get? .x12 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.dst
  have r13_21 : t21.regs.get? .x13 = some (origin c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.originReg
  have r14_21 : t21.regs.get? .x14 = some (amount c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.amountReg
  have r5_21 : t21.regs.get? .x5 = some 262144#64 :=
    updated _ (by decide)
  let t22 := advanceRegister c.base 21 t21 .x5 262168#64
  have step21 : ClosedStep c p 21 (wrapperEvent c 21) t21 t22 := by
    refine ClosedStep.writeRegister e at21.stable at21.loaded 21 at21.pc .x5 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 5) (.Regidx 5) 24 262144#64 (read5 m _ (read_prepared eq (by decide) r5_21)) ?_
    rfl
  have at22 : AtSite c p s t22 22 := at21.register _ _ rfl rfl
  have save22 : Saved c p s t22 [1, 0] := save21.transfer rfl
  have r2_22 : t22.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r2_21
  have r12_22 : t22.regs.get? .x12 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r12_21
  have r13_22 : t22.regs.get? .x13 = some (origin c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r13_21
  have r14_22 : t22.regs.get? .x14 = some (amount c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r14_21
  have r5_22 : t22.regs.get? .x5 = some 262168#64 :=
    updated _ (by decide)
  let t23 := storeAdvanced p c.base 22 t22 (c.slot 16) (field c 2)
  have step22 : ClosedStep c p 22 (wrapperEvent c 22 (some (true,c.slot 16,8))) t22 t23 := by
    refine ClosedStep.store e at22.stable at22.loaded 22 at22.pc (.Regidx 5) (.Regidx 2) 16 rfl
      c.frameBase (c.slot 16) rfl (slotWritable c 2) (stack_slot c 16 (by decide) aligned) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_22))) (fun m eq => (read5 m _ (read_prepared eq (by decide) r5_22))) ?_
    change wrapperEvent c 22 ((t22.regs.get? .x2).map fun v => (true,v+16,8)) = _
    rw [r2_22]
    rfl
  have at23 : AtSite c p s t23 23 := at22.store e _ _ (slotWritable c 2) rfl
  have save23 := save22.store e 22 2
  have r2_23 : t23.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_22
  have r12_23 : t23.regs.get? .x12 = some c.events :=
    (stored_reg _ _ (by decide) (by decide)).trans r12_22
  have r13_23 : t23.regs.get? .x13 = some (origin c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r13_22
  have r14_23 : t23.regs.get? .x14 = some (amount c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r14_22
  let t24 := storeAdvanced p c.base 23 t23 (c.slot 24) (field c 3)
  have step23 : ClosedStep c p 23 (wrapperEvent c 23 (some (true,c.slot 24,8))) t23 t24 := by
    refine ClosedStep.store e at23.stable at23.loaded 23 at23.pc (.Regidx 13) (.Regidx 2) 24 rfl
      c.frameBase (c.slot 24) rfl (slotWritable c 3) (stack_slot c 24 (by decide) aligned) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_23))) (fun m eq => (read13 m _ (read_prepared eq (by decide) r13_23))) ?_
    change wrapperEvent c 23 ((t23.regs.get? .x2).map fun v => (true,v+24,8)) = _
    rw [r2_23]
    rfl
  have at24 : AtSite c p s t24 24 := at23.store e _ _ (slotWritable c 3) rfl
  have save24 := save23.store e 23 3
  have r2_24 : t24.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_23
  have r12_24 : t24.regs.get? .x12 = some c.events :=
    (stored_reg _ _ (by decide) (by decide)).trans r12_23
  have r14_24 : t24.regs.get? .x14 = some (amount c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r14_23
  let t25 := advanceRegister c.base 24 t24 .x5 24#64
  have step24 : ClosedStep c p 24 (wrapperEvent c 24) t24 t25 := by
    refine ClosedStep.writeRegister e at24.stable at24.loaded 24 at24.pc .x5 _ (by decide) rfl ?_
    intro m _
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 24 0#64 rfl ?_
    rfl
  have at25 : AtSite c p s t25 25 := at24.register _ _ rfl rfl
  have save25 : Saved c p s t25 [3, 2, 1, 0] := save24.transfer rfl
  have r2_25 : t25.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r2_24
  have r12_25 : t25.regs.get? .x12 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r12_24
  have r14_25 : t25.regs.get? .x14 = some (amount c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r14_24
  have r5_25 : t25.regs.get? .x5 = some 24#64 :=
    updated _ (by decide)
  let t26 := storeAdvanced p c.base 25 t25 (c.slot 32) (field c 4)
  have step25 : ClosedStep c p 25 (wrapperEvent c 25 (some (true,c.slot 32,8))) t25 t26 := by
    refine ClosedStep.store e at25.stable at25.loaded 25 at25.pc (.Regidx 5) (.Regidx 2) 32 rfl
      c.frameBase (c.slot 32) rfl (slotWritable c 4) (stack_slot c 32 (by decide) aligned) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_25))) (fun m eq => (read5 m _ (read_prepared eq (by decide) r5_25))) ?_
    change wrapperEvent c 25 ((t25.regs.get? .x2).map fun v => (true,v+32,8)) = _
    rw [r2_25]
    rfl
  have at26 : AtSite c p s t26 26 := at25.store e _ _ (slotWritable c 4) rfl
  have save26 := save25.store e 25 4
  have r2_26 : t26.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_25
  have r12_26 : t26.regs.get? .x12 = some c.events :=
    (stored_reg _ _ (by decide) (by decide)).trans r12_25
  have r14_26 : t26.regs.get? .x14 = some (amount c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r14_25
  let t27 := storeAdvanced p c.base 26 t26 (c.slot 40) (field c 5)
  have step26 : ClosedStep c p 26 (wrapperEvent c 26 (some (true,c.slot 40,8))) t26 t27 := by
    refine ClosedStep.store e at26.stable at26.loaded 26 at26.pc (.Regidx 14) (.Regidx 2) 40 rfl
      c.frameBase (c.slot 40) rfl (slotWritable c 5) (stack_slot c 40 (by decide) aligned) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_26))) (fun m eq => (read14 m _ (read_prepared eq (by decide) r14_26))) ?_
    change wrapperEvent c 26 ((t26.regs.get? .x2).map fun v => (true,v+40,8)) = _
    rw [r2_26]
    rfl
  have at27 : AtSite c p s t27 27 := at26.store e _ _ (slotWritable c 5) rfl
  have save27 := save26.store e 26 5
  have r2_27 : t27.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_26
  have r12_27 : t27.regs.get? .x12 = some c.events :=
    (stored_reg _ _ (by decide) (by decide)).trans r12_26
  let t28 := advanceRegister c.base 27 t27 .x10 (c.slot 0)
  have step27 : ClosedStep c p 27 (wrapperEvent c 27) t27 t28 := by
    refine ClosedStep.writeRegister e at27.stable at27.loaded 27 at27.pc .x10 _ (by decide) rfl ?_
    intro m eq
    refine execute_add m _ (.Regidx 2) (.Regidx 0) (.Regidx 10) 0#64 _ rfl (read2 m _ (read_prepared eq (by decide) r2_27)) ?_
    rw [BitVec.zero_add]
    simp only [Call.slot, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
    rfl
  have at28 : AtSite c p s t28 28 := at27.register _ _ rfl rfl
  have save28 : Saved c p s t28 [5, 4, 3, 2, 1, 0] := save27.transfer rfl
  have r2_28 : t28.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r2_27
  have r12_28 : t28.regs.get? .x12 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r12_27
  have r10_28 : t28.regs.get? .x10 = some (c.slot 0) :=
    updated _ (by decide)
  let t29 := advanceRegister c.base 28 t28 .x11 (c.slot 48)
  have step28 : ClosedStep c p 28 (wrapperEvent c 28) t28 t29 := by
    refine ClosedStep.writeRegister e at28.stable at28.loaded 28 at28.pc .x11 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 48 c.frameBase (read2 m _ (read_prepared eq (by decide) r2_28)) ?_
    rfl
  have at29 : AtSite c p s t29 29 := at28.register _ _ rfl rfl
  have save29 : Saved c p s t29 [5, 4, 3, 2, 1, 0] := save28.transfer rfl
  have r2_29 : t29.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r2_28
  have r12_29 : t29.regs.get? .x12 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r12_28
  have r10_29 : t29.regs.get? .x10 = some (c.slot 0) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r10_28
  have r11_29 : t29.regs.get? .x11 = some (c.slot 48) :=
    updated _ (by decide)
  have step29 := callEdge e at29
  refine ⟨enterLeaf c.base t29, ?_, ?_, at29.loaded.memory rfl, save29.transfer rfl, read_put _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · exact (register_chain step20 (register_chain step21 (register_chain step22 (register_chain step23 (register_chain step24 (register_chain step25 (register_chain step26 (register_chain step27 (register_chain step28 (register_chain step29 (.done _)))))))))))
  · exact (((at29.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  · rw [enterLeaf, read_put_other _ _ _ _ (by decide), read_put]
    exact congrArg some (next_pc _ 29 30 rfl)
  · exact (enterLeaf_reg (by decide) (by decide) (by decide)).trans r2_29
  · exact (enterLeaf_reg (by decide) (by decide) (by decide)).trans r10_29
  · exact (enterLeaf_reg (by decide) (by decide) (by decide)).trans r11_29
  · exact (enterLeaf_reg (by decide) (by decide) (by decide)).trans r12_29

end Libp2p.QEvDrop.RISCV64
