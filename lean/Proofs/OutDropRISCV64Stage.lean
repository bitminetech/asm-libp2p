import Proofs.OutDropRISCV64Frame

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

private theorem execute_sub (s after : Machine) (rs2 rs1 dst : regidx) (x y : BitVec 64)
    (first : (rX_bits rs1).run s = .ok x s) (second : (rX_bits rs2).run s = .ok y s)
    (write : (wX_bits dst (x - y)).run s = .ok () after) :
    (execute_RTYPE rs2 rs1 dst .SUB).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, run_pure, first, second, write, RETIRE_SUCCESS]

structure Staged (c : Call) (p : Placement) (s t : Machine) : Prop where
  site : AtSite c p s t 11
  saved : Saved c p s t [9,8,7]
  stack : t.regs.get? .x2 = some c.frameBase
  count : t.regs.get? .x5 = some c.countWord
  difference : t.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count))
  limit : t.regs.get? .x7 = some 768#64
  state : t.regs.get? .x11 = some c.state
  one : t.regs.get? .x28 = some 1#64

theorem stage (e : Entry c p s) (valid : accepts c.length c.count) :
    ∃ t, ClosedPath c p (path c [0,1,2,3,4,5,6,7,8,9,10]) s t ∧ Staged c p s t := by
  obtain ⟨t5, first, h⟩ := checked e valid
  have at5 := h.site
  have save5 : Saved c p s t5 [] := ⟨fun _ _ => by rw [h.mem], by simp⟩
  let t6 := advanceRegister c.base 5 t5 .x2 c.frameBase
  have step5 : ClosedStep c p 5 t5 t6 := by
    refine ClosedStep.writeRegister e at5.stable at5.loaded 5 at5.pc .x2 _ (by decide) rfl ?_
    intro m eq
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 2) (.Regidx 2) (-80) c.stack
      (read2 m _ (read_prepared eq (by decide) h.stack)) ?_
    unfold Call.frameBase
    rw [BitVec.sub_eq_add_neg]
    rfl
  have at6 : AtSite c p s t6 6 := at5.register _ _ rfl rfl
  have save6 : Saved c p s t6 [] := save5.transfer rfl
  have r1_6 : t6.regs.get? .x1 = some c.returnPC :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans h.link
  have r2_6 : t6.regs.get? .x2 = some c.frameBase :=
    advancedReg _ (by decide)
  have r5_6 : t6.regs.get? .x5 = some c.countWord :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans h.count
  have r6_6 : t6.regs.get? .x6 = some c.lengthWord :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans h.length
  have r7_6 : t6.regs.get? .x7 = some 768#64 :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans h.capacity
  have r11_6 : t6.regs.get? .x11 = some c.state :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans h.state
  let t7 := advanceRegister c.base 6 t6 .x6 (BitVec.ofNat 64 (c.length - c.count))
  have step6 : ClosedStep c p 6 t6 t7 := by
    refine ClosedStep.writeRegister e at6.stable at6.loaded 6 at6.pc .x6 _ (by decide) rfl ?_
    intro m eq
    refine execute_sub m _ (.Regidx 5) (.Regidx 6) (.Regidx 6) c.lengthWord c.countWord
      (read6 m _ (read_prepared eq (by decide) r6_6)) (read5 m _ (read_prepared eq (by decide) r5_6)) ?_
    have sub : c.lengthWord - c.countWord = BitVec.ofNat 64 (c.length - c.count) := by
      rw [← show (c.lengthWord - c.countWord).toNat = c.length - c.count from
        BitVec.toNat_sub_of_le (show c.countWord ≤ c.lengthWord from valid.1)]
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rw [sub]
    rfl
  have at7 : AtSite c p s t7 7 := at6.register _ _ rfl rfl
  have save7 : Saved c p s t7 [] := save6.transfer rfl
  have r1_7 : t7.regs.get? .x1 = some c.returnPC :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r1_6
  have r2_7 : t7.regs.get? .x2 = some c.frameBase :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r2_6
  have r5_7 : t7.regs.get? .x5 = some c.countWord :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r5_6
  have r6_7 : t7.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    advancedReg _ (by decide)
  have r7_7 : t7.regs.get? .x7 = some 768#64 :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r7_6
  have r11_7 : t7.regs.get? .x11 = some c.state :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r11_6
  let t8 := storeAdvanced p c.base 7 t7 (c.slot 7) (c.savedWord 7)
  have step7 : ClosedStep c p 7 t7 t8 := by
    refine ClosedStep.store e at7.stable at7.loaded 7 at7.pc (.Regidx 11) (.Regidx 2) 56 rfl
      c.frameBase (c.slot 7) rfl (slotWritable c 7) (slotAligned e 7) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_7))) (fun m eq => (read11 m _ (read_prepared eq (by decide) r11_7))) ?_
    exact observedStore (src := .Regidx 11) (imm := 56) rfl (read2 t7 _ r2_7) rfl rfl
  have at8 : AtSite c p s t8 8 := at7.store e _ _ (slotWritable c 7) rfl
  have save8 := save7.save e 7 7
  have r1_8 : t8.regs.get? .x1 = some c.returnPC :=
    (stored_reg _ _ (by decide) (by decide)).trans r1_7
  have r2_8 : t8.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_7
  have r5_8 : t8.regs.get? .x5 = some c.countWord :=
    (stored_reg _ _ (by decide) (by decide)).trans r5_7
  have r6_8 : t8.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (stored_reg _ _ (by decide) (by decide)).trans r6_7
  have r7_8 : t8.regs.get? .x7 = some 768#64 :=
    (stored_reg _ _ (by decide) (by decide)).trans r7_7
  have r11_8 : t8.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans r11_7
  let t9 := storeAdvanced p c.base 8 t8 (c.slot 8) (c.savedWord 8)
  have step8 : ClosedStep c p 8 t8 t9 := by
    refine ClosedStep.store e at8.stable at8.loaded 8 at8.pc (.Regidx 6) (.Regidx 2) 64 rfl
      c.frameBase (c.slot 8) rfl (slotWritable c 8) (slotAligned e 8) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_8))) (fun m eq => (read6 m _ (read_prepared eq (by decide) r6_8))) ?_
    exact observedStore (src := .Regidx 6) (imm := 64) rfl (read2 t8 _ r2_8) rfl rfl
  have at9 : AtSite c p s t9 9 := at8.store e _ _ (slotWritable c 8) rfl
  have save9 := save8.save e 8 8
  have r1_9 : t9.regs.get? .x1 = some c.returnPC :=
    (stored_reg _ _ (by decide) (by decide)).trans r1_8
  have r2_9 : t9.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_8
  have r5_9 : t9.regs.get? .x5 = some c.countWord :=
    (stored_reg _ _ (by decide) (by decide)).trans r5_8
  have r6_9 : t9.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (stored_reg _ _ (by decide) (by decide)).trans r6_8
  have r7_9 : t9.regs.get? .x7 = some 768#64 :=
    (stored_reg _ _ (by decide) (by decide)).trans r7_8
  have r11_9 : t9.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans r11_8
  let t10 := storeAdvanced p c.base 9 t9 (c.slot 9) (c.savedWord 9)
  have step9 : ClosedStep c p 9 t9 t10 := by
    refine ClosedStep.store e at9.stable at9.loaded 9 at9.pc (.Regidx 1) (.Regidx 2) 72 rfl
      c.frameBase (c.slot 9) rfl (slotWritable c 9) (slotAligned e 9) _
      (fun m eq => (read2 m _ (read_prepared eq (by decide) r2_9))) (fun m eq => (read1 m _ (read_prepared eq (by decide) r1_9))) ?_
    exact observedStore (src := .Regidx 1) (imm := 72) rfl (read2 t9 _ r2_9) rfl rfl
  have at10 : AtSite c p s t10 10 := at9.store e _ _ (slotWritable c 9) rfl
  have save10 := save9.save e 9 9
  have r2_10 : t10.regs.get? .x2 = some c.frameBase :=
    (stored_reg _ _ (by decide) (by decide)).trans r2_9
  have r5_10 : t10.regs.get? .x5 = some c.countWord :=
    (stored_reg _ _ (by decide) (by decide)).trans r5_9
  have r6_10 : t10.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (stored_reg _ _ (by decide) (by decide)).trans r6_9
  have r7_10 : t10.regs.get? .x7 = some 768#64 :=
    (stored_reg _ _ (by decide) (by decide)).trans r7_9
  have r11_10 : t10.regs.get? .x11 = some c.state :=
    (stored_reg _ _ (by decide) (by decide)).trans r11_9
  let t11 := advanceRegister c.base 10 t10 .x28 1#64
  have step10 : ClosedStep c p 10 t10 t11 := by
    refine ClosedStep.writeRegister e at10.stable at10.loaded 10 at10.pc .x28 _ (by decide) rfl ?_
    intro m _
    refine ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 28) 1 0#64
      rfl ?_
    rfl
  have at11 : AtSite c p s t11 11 := at10.register _ _ rfl rfl
  have save11 : Saved c p s t11 [9,8,7] := save10.transfer rfl
  have r2_11 : t11.regs.get? .x2 = some c.frameBase :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r2_10
  have r5_11 : t11.regs.get? .x5 = some c.countWord :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r5_10
  have r6_11 : t11.regs.get? .x6 = some (BitVec.ofNat 64 (c.length - c.count)) :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r6_10
  have r7_11 : t11.regs.get? .x7 = some 768#64 :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r7_10
  have r11_11 : t11.regs.get? .x11 = some c.state :=
    (advancedOther _ (by decide) (by decide) (by decide)).trans r11_10
  have r28_11 : t11.regs.get? .x28 = some 1#64 :=
    advancedReg _ (by decide)
  exact ⟨t11, first.concat (register_chain step5 (register_chain step6 (register_chain step7 (register_chain step8 (register_chain step9 (register_chain step10 (.done _))))))),
    at11, save11, r2_11, r5_11, r6_11, r7_11, r11_11, r28_11⟩

end Libp2p.OutDrop.RISCV64
