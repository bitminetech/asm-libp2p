import Proofs.OutDropRISCV64Stage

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

private theorem execute_add (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x + y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .ADD).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]


abbrev savedSlots : List (Fin 10) := [5,4,3,2,1,0,9,8,7]

structure Ready (c : Call) (p : Placement) (s t : Machine) : Prop where
  stable : Stable p s t
  loaded : Loaded c p t
  saved : Saved c p s t savedSlots
  pc : t.regs.get? .PC = some (callee c.base)
  link : t.regs.get? .x1 = some (resume c.base)
  stack : t.regs.get? .x2 = some c.frameBase
  descriptor : t.regs.get? .x10 = some (c.slot 0)
  source : t.regs.get? .x11 = some (c.slot 6)
  dest : t.regs.get? .x12 = some c.payload

theorem ready (e : Entry c p s) (valid : accepts c.length c.count) :
    ∃ t, ClosedPath c p c.prefix s t ∧ Ready c p s t := by
  obtain ⟨t11, first, h⟩ := stage e valid
  have at11 := h.site
  have save11 := h.saved
  let t12 := storeAdvanced p c.base 11 t11 (c.slot 0) (c.savedWord 0)
  have step11 : ClosedStep c p 11 t11 t12 := by
    refine ClosedStep.store e at11.stable at11.loaded 11 at11.pc (.Regidx 28) (.Regidx 2) 0 rfl
      c.frameBase (c.slot 0) rfl (slotWritable c 0) (slotAligned e 0) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) h.stack))) (fun m eq => (read28 m _ (read_prepared eq (by decide) h.one))) ?_
    exact observedStore (src := .Regidx 28) (imm := 0) rfl (read2 t11 _ h.stack) rfl rfl
  have at12 : AtSite c p s t12 12 := at11.store e _ _ (slotWritable c 0) rfl
  have save12 := save11.save e 11 0
  have r2_12 : t12.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans h.stack
  have r5_12 : t12.regs.get? .x5 = some c.countWord :=
    (stored_reg _ _ (by decide) (by decide)).trans h.count
  have r6_12 : t12.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (stored_reg _ _ (by decide) (by decide)).trans h.difference
  have r7_12 : t12.regs.get? .x7 = some 768#64 :=
    (stored_reg _ _ (by decide) (by decide)).trans h.limit
  have r11_12 : t12.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans h.state
  let t13 := storeAdvanced p c.base 12 t12 (c.slot 1) (c.savedWord 1)
  have step12 : ClosedStep c p 12 t12 t13 := by
    refine ClosedStep.store e at12.stable at12.loaded 12 at12.pc (.Regidx 0) (.Regidx 2) 8 rfl
      c.frameBase (c.slot 1) rfl (slotWritable c 1) (slotAligned e 1) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_12))) (fun m eq => rfl) ?_
    exact observedStore (src := .Regidx 0) (imm := 8) rfl (read2 t12 _ r2_12) rfl rfl
  have at13 : AtSite c p s t13 13 := at12.store e _ _ (slotWritable c 1) rfl
  have save13 := save12.save e 12 1
  have r2_13 : t13.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_12
  have r5_13 : t13.regs.get? .x5 = some c.countWord :=
    (stored_reg _ _ (by decide) (by decide)).trans r5_12
  have r6_13 : t13.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (stored_reg _ _ (by decide) (by decide)).trans r6_12
  have r7_13 : t13.regs.get? .x7 = some 768#64 :=
    (stored_reg _ _ (by decide) (by decide)).trans r7_12
  have r11_13 : t13.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans r11_12
  let t14 := storeAdvanced p c.base 13 t13 (c.slot 2) (c.savedWord 2)
  have step13 : ClosedStep c p 13 t13 t14 := by
    refine ClosedStep.store e at13.stable at13.loaded 13 at13.pc (.Regidx 7) (.Regidx 2) 16 rfl
      c.frameBase (c.slot 2) rfl (slotWritable c 2) (slotAligned e 2) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_13))) (fun m eq => (read7 m _ (read_prepared eq (by decide) r7_13))) ?_
    exact observedStore (src := .Regidx 7) (imm := 16) rfl (read2 t13 _ r2_13) rfl rfl
  have at14 : AtSite c p s t14 14 := at13.store e _ _ (slotWritable c 2) rfl
  have save14 := save13.save e 13 2
  have r2_14 : t14.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_13
  have r5_14 : t14.regs.get? .x5 = some c.countWord :=
    (stored_reg _ _ (by decide) (by decide)).trans r5_13
  have r6_14 : t14.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (stored_reg _ _ (by decide) (by decide)).trans r6_13
  have r11_14 : t14.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans r11_13
  let t15 := storeAdvanced p c.base 14 t14 (c.slot 3) (c.savedWord 3)
  have step14 : ClosedStep c p 14 t14 t15 := by
    refine ClosedStep.store e at14.stable at14.loaded 14 at14.pc (.Regidx 5) (.Regidx 2) 24 rfl
      c.frameBase (c.slot 3) rfl (slotWritable c 3) (slotAligned e 3) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_14))) (fun m eq => (read5 m _ (read_prepared eq (by decide) r5_14))) ?_
    exact observedStore (src := .Regidx 5) (imm := 24) rfl (read2 t14 _ r2_14) rfl rfl
  have at15 : AtSite c p s t15 15 := at14.store e _ _ (slotWritable c 3) rfl
  have save15 := save14.save e 14 3
  have r2_15 : t15.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_14
  have r6_15 : t15.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (stored_reg _ _ (by decide) (by decide)).trans r6_14
  have r11_15 : t15.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans r11_14
  let t16 := storeAdvanced p c.base 15 t15 (c.slot 4) (c.savedWord 4)
  have step15 : ClosedStep c p 15 t15 t16 := by
    refine ClosedStep.store e at15.stable at15.loaded 15 at15.pc (.Regidx 0) (.Regidx 2) 32 rfl
      c.frameBase (c.slot 4) rfl (slotWritable c 4) (slotAligned e 4) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_15))) (fun m eq => rfl) ?_
    exact observedStore (src := .Regidx 0) (imm := 32) rfl (read2 t15 _ r2_15) rfl rfl
  have at16 : AtSite c p s t16 16 := at15.store e _ _ (slotWritable c 4) rfl
  have save16 := save15.save e 15 4
  have r2_16 : t16.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_15
  have r6_16 : t16.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (stored_reg _ _ (by decide) (by decide)).trans r6_15
  have r11_16 : t16.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans r11_15
  let t17 := storeAdvanced p c.base 16 t16 (c.slot 5) (c.savedWord 5)
  have step16 : ClosedStep c p 16 t16 t17 := by
    refine ClosedStep.store e at16.stable at16.loaded 16 at16.pc (.Regidx 6) (.Regidx 2) 40 rfl
      c.frameBase (c.slot 5) rfl (slotWritable c 5) (slotAligned e 5) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_16))) (fun m eq => (read6 m _ (read_prepared eq (by decide) r6_16))) ?_
    exact observedStore (src := .Regidx 6) (imm := 40) rfl (read2 t16 _ r2_16) rfl rfl
  have at17 : AtSite c p s t17 17 := at16.store e _ _ (slotWritable c 5) rfl
  have save17 := save16.save e 16 5
  have r2_17 : t17.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_16
  have r11_17 : t17.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans r11_16
  let t18 := advanceRegister c.base 17 t17 .x12 c.payload
  have step17 : ClosedStep c p 17 t17 t18 := by
    refine ClosedStep.writeRegister e at17.stable at17.loaded 17 at17.pc .x12 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 11) (.Regidx 12) 8 c.state
      (read11 m _ (read_prepared eq (by decide) r11_17)) ?_
    rfl
  have at18 : AtSite c p s t18 18 := at17.register _ _ rfl rfl
  have save18 : Saved c p s t18 [5,4,3,2,1,0,9,8,7] := save17.transfer rfl
  have r2_18 : t18.regs.get? .x2 = some c.frameBase :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r2_17
  have r11_18 : t18.regs.get? .x11 = some c.state :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r11_17
  have r12_18 : t18.regs.get? .x12 = some c.payload :=
    advancedReg _ (by decide)
  let t19 := advanceRegister c.base 18 t18 .x11 (c.slot 6)
  have step18 : ClosedStep c p 18 t18 t19 := by
    refine ClosedStep.writeRegister e at18.stable at18.loaded 18 at18.pc .x11 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 11) 48 c.frameBase
      (read2 m _ (read_prepared eq (by decide) r2_18)) ?_
    rfl
  have at19 : AtSite c p s t19 19 := at18.register _ _ rfl rfl
  have save19 : Saved c p s t19 [5,4,3,2,1,0,9,8,7] := save18.transfer rfl
  have r2_19 : t19.regs.get? .x2 = some c.frameBase :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r2_18
  have r11_19 : t19.regs.get? .x11 = some (c.slot 6) :=
    advancedReg _ (by decide)
  have r12_19 : t19.regs.get? .x12 = some c.payload :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r12_18
  let t20 := advanceRegister c.base 19 t19 .x10 (c.slot 0)
  have step19 : ClosedStep c p 19 t19 t20 := by
    refine ClosedStep.writeRegister e at19.stable at19.loaded 19 at19.pc .x10 _ (by decide) rfl ?_
    intro m eq
    refine execute_add m _ (.Regidx 2) (.Regidx 0) (.Regidx 10) 0#64 c.frameBase rfl
      (read2 m _ (read_prepared eq (by decide) r2_19)) ?_
    rw [BitVec.zero_add]
    simp only [Call.slot, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
    rfl
  have at20 : AtSite c p s t20 20 := at19.register _ _ rfl rfl
  have save20 : Saved c p s t20 [5,4,3,2,1,0,9,8,7] := save19.transfer rfl
  have r2_20 : t20.regs.get? .x2 = some c.frameBase :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r2_19
  have r10_20 : t20.regs.get? .x10 = some (c.slot 0) :=
    advancedReg _ (by decide)
  have r11_20 : t20.regs.get? .x11 = some (c.slot 6) :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r11_19
  have r12_20 : t20.regs.get? .x12 = some c.payload :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r12_19
  have step20 := callEdge e at20
  refine ⟨enterCopy c.base t20, ?_, ?_, at20.loaded.memory rfl, save20.transfer rfl, read_put _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Call.prefix, if_neg (Nat.not_lt_of_ge valid.2), if_neg (Nat.not_lt_of_ge valid.1)]
    exact first.concat (register_chain step11 (register_chain step12 (register_chain step13 (register_chain step14 (register_chain step15 (register_chain step16 (register_chain step17 (register_chain step18 (register_chain step19 (register_chain step20 (.done _)))))))))))
  · exact (((at20.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .x1 _ rfl).put .PC _ rfl
  · rw [enterCopy, read_put_other _ _ _ _ (by decide), read_put]
    exact congrArg some (nextPC _ 20 21 rfl)
  · exact (enterCopy_reg (by decide) (by decide) (by decide)).trans r2_20
  · exact (enterCopy_reg (by decide) (by decide) (by decide)).trans r10_20
  · exact (enterCopy_reg (by decide) (by decide) (by decide)).trans r11_20
  · exact (enterCopy_reg (by decide) (by decide) (by decide)).trans r12_20

end Libp2p.OutDrop.RISCV64
