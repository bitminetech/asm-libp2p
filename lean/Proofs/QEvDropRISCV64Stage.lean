import Proofs.QEvDropRISCV64Edges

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

private theorem execute_sub (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x - y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .SUB).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]


structure Stage (c : Call) (p : Placement) (s t : Machine) : Prop where
  site : AtSite c p s t 20
  saved : Saved c p s t [1,0]
  stack : t.regs.get? .x2 = some c.frameBase
  dst : t.regs.get? .x12 = some c.events
  originReg : t.regs.get? .x13 = some (origin c)
  amountReg : t.regs.get? .x14 = some (amount c)

theorem stage (e : Entry c p s) {n : Nat}
    (h : LoopAt c p s t13 13 (removed c.records c.accepted) n) :
    ∃ u, ClosedRun c p t13 ((prepareTrace c).take 7 |>.map Sum.inl) u ∧ Stage c p s u := by
  have at13 := h.site
  have aligned := frame_aligned e.stackAligned e.stackFits
  let t14 := advanceRegister c.base 13 t13 .x14 (amount c)
  have step13 : ClosedStep c p 13 (wrapperEvent c 13) t13 t14 := by
    refine ClosedStep.writeRegister e at13.stable at13.loaded 13 at13.pc .x14 _ (by decide) rfl ?_
    intro m eq
    refine execute_sub m _ (.Regidx 13) (.Regidx 14) (.Regidx 14) _ _
      (read14 m _ (read_prepared eq (by decide) h.limit)) (read13 m _ (read_prepared eq (by decide) h.position)) ?_
    have sub : BitVec.ofNat 64 (byteCount c.records) - BitVec.ofNat 64 (removed c.records c.accepted) =
        amount c := by
      rw [← count_conservation c.records c.accepted, BitVec.ofNat_add, BitVec.add_comm,
        BitVec.add_sub_cancel]
      rfl
    rw [sub]
    rfl
  have at14 : AtSite c p s t14 14 := at13.register _ _ rfl rfl
  have r2_14 : t14.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.stack
  have r10_14 : t14.regs.get? .x10 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.queue
  have r13_14 : t14.regs.get? .x13 = some (BitVec.ofNat 64 (removed c.records c.accepted)) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans h.position
  have r14_14 : t14.regs.get? .x14 = some (amount c) :=
    updated _ (by decide)
  let t15 := storeAdvanced p c.base 14 t14 (c.queue 16) (amount c)
  have step14 : ClosedStep c p 14 (wrapperEvent c 14 (some (true,c.queue 16,8))) t14 t15 := by
    refine ClosedStep.store e at14.stable at14.loaded 14 at14.pc (.Regidx 14) (.Regidx 10) 16 rfl
      c.events (c.queue 16) rfl (.inl rfl) (aligned_offset _ 16 e.stateAligned (by decide)) _
      (fun m eq => (read10 m _ (read_prepared eq (by decide) r10_14))) (fun m eq => (read14 m _ (read_prepared eq (by decide) r14_14))) ?_
    change wrapperEvent c 14 ((t14.regs.get? .x10).map fun v => (true,v+16,8)) = _
    rw [r10_14]
    rfl
  have at15 : AtSite c p s t15 15 := at14.store e _ _ (.inl rfl) rfl
  have save15 := countSaved e (show SavedLink c p s t14 from h.mem)
  have r2_15 : t15.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_14
  have r10_15 : t15.regs.get? .x10 = some c.events :=
    (stored_reg _ _ (by decide) (by decide)).trans r10_14
  have r13_15 : t15.regs.get? .x13 = some (BitVec.ofNat 64 (removed c.records c.accepted)) :=
    (stored_reg _ _ (by decide) (by decide)).trans r13_14
  have r14_15 : t15.regs.get? .x14 = some (amount c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r14_14
  let t16 := advanceRegister c.base 15 t15 .x13 (origin c)
  have step15 : ClosedStep c p 15 (wrapperEvent c 15) t15 t16 := by
    refine ClosedStep.writeRegister e at15.stable at15.loaded 15 at15.pc .x13 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 13) (.Regidx 13) 24 (BitVec.ofNat 64 (removed c.records c.accepted)) (read13 m _ (read_prepared eq (by decide) r13_15)) ?_
    unfold origin
    rw [BitVec.ofNat_add, BitVec.add_comm]
    rfl
  have at16 : AtSite c p s t16 16 := at15.register _ _ rfl rfl
  have save16 : Saved c p s t16 [] := save15.transfer rfl
  have r2_16 : t16.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r2_15
  have r10_16 : t16.regs.get? .x10 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r10_15
  have r13_16 : t16.regs.get? .x13 = some (origin c) :=
    updated _ (by decide)
  have r14_16 : t16.regs.get? .x14 = some (amount c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r14_15
  let t17 := advanceRegister c.base 16 t16 .x12 c.events
  have step16 : ClosedStep c p 16 (wrapperEvent c 16) t16 t17 := by
    refine ClosedStep.writeRegister e at16.stable at16.loaded 16 at16.pc .x12 _ (by decide) rfl ?_
    intro m eq
    refine execute_add m _ (.Regidx 10) (.Regidx 0) (.Regidx 12) 0#64 _ rfl (read10 m _ (read_prepared eq (by decide) r10_16)) ?_
    rw [BitVec.zero_add]
    rfl
  have at17 : AtSite c p s t17 17 := at16.register _ _ rfl rfl
  have save17 : Saved c p s t17 [] := save16.transfer rfl
  have r2_17 : t17.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r2_16
  have r13_17 : t17.regs.get? .x13 = some (origin c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r13_16
  have r14_17 : t17.regs.get? .x14 = some (amount c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r14_16
  have r12_17 : t17.regs.get? .x12 = some c.events :=
    updated _ (by decide)
  let t18 := advanceRegister c.base 17 t17 .x5 1#64
  have step17 : ClosedStep c p 17 (wrapperEvent c 17) t17 t18 := by
    refine ClosedStep.writeRegister e at17.stable at17.loaded 17 at17.pc .x5 _ (by decide) rfl ?_
    intro m _
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 5) 1 0#64 rfl ?_
    rfl
  have at18 : AtSite c p s t18 18 := at17.register _ _ rfl rfl
  have save18 : Saved c p s t18 [] := save17.transfer rfl
  have r2_18 : t18.regs.get? .x2 = some c.frameBase :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r2_17
  have r13_18 : t18.regs.get? .x13 = some (origin c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r13_17
  have r14_18 : t18.regs.get? .x14 = some (amount c) :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r14_17
  have r12_18 : t18.regs.get? .x12 = some c.events :=
    (unchanged _ (by decide) (by decide) (by decide)).trans r12_17
  have r5_18 : t18.regs.get? .x5 = some 1#64 :=
    updated _ (by decide)
  let t19 := storeAdvanced p c.base 18 t18 (c.slot 0) (field c 0)
  have step18 : ClosedStep c p 18 (wrapperEvent c 18 (some (true,c.slot 0,8))) t18 t19 := by
    refine ClosedStep.store e at18.stable at18.loaded 18 at18.pc (.Regidx 5) (.Regidx 2) 0 rfl
      c.frameBase (c.slot 0) (by change c.frameBase + 0#64 = c.frameBase + 0#64; rfl) (slotWritable c 0) (stack_slot c 0 (by decide) aligned) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_18))) (fun m eq => (read5 m _ (read_prepared eq (by decide) r5_18))) ?_
    change wrapperEvent c 18 ((t18.regs.get? .x2).map fun v => (true,v,8)) = _
    rw [r2_18]
    simp [Call.slot]
  have at19 : AtSite c p s t19 19 := at18.store e _ _ (slotWritable c 0) rfl
  have save19 := save18.store e 18 0
  have r2_19 : t19.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_18
  have r13_19 : t19.regs.get? .x13 = some (origin c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r13_18
  have r14_19 : t19.regs.get? .x14 = some (amount c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r14_18
  have r12_19 : t19.regs.get? .x12 = some c.events :=
    (stored_reg _ _ (by decide) (by decide)).trans r12_18
  let t20 := storeAdvanced p c.base 19 t19 (c.slot 8) (field c 1)
  have step19 : ClosedStep c p 19 (wrapperEvent c 19 (some (true,c.slot 8,8))) t19 t20 := by
    refine ClosedStep.store e at19.stable at19.loaded 19 at19.pc (.Regidx 0) (.Regidx 2) 8 rfl
      c.frameBase (c.slot 8) rfl (slotWritable c 1) (stack_slot c 8 (by decide) aligned) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_19))) (fun m eq => rfl) ?_
    change wrapperEvent c 19 ((t19.regs.get? .x2).map fun v => (true,v+8,8)) = _
    rw [r2_19]
    rfl
  have at20 : AtSite c p s t20 20 := at19.store e _ _ (slotWritable c 1) rfl
  have save20 := save19.store e 19 1
  have r2_20 : t20.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_19
  have r13_20 : t20.regs.get? .x13 = some (origin c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r13_19
  have r14_20 : t20.regs.get? .x14 = some (amount c) :=
    (stored_reg _ _ (by decide) (by decide)).trans r14_19
  have r12_20 : t20.regs.get? .x12 = some c.events :=
    (stored_reg _ _ (by decide) (by decide)).trans r12_19
  exact ⟨t20,(register_chain step13 (register_chain step14 (register_chain step15 (register_chain step16 (register_chain step17 (register_chain step18 (register_chain step19 (.done _)))))))),at20,save20,r2_20,r12_20,r13_20,r14_20⟩

end Libp2p.QEvDrop.RISCV64
