import Proofs.HeapFreeRISCV64Loop
import Proofs.ObservedRISCV64
noncomputable section
namespace Libp2p.HeapFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem checkSetup (e : Boundary c p s) (l2 : Live c p s t 2)
    {k : Block} (eq : c.q.block = some k) (m : t.mem = s.mem)
    (base : t.regs.get? .x10 = some c.state)
    (offset : t.regs.get? .x13 = some (word (c.q.start+k.pos+16))) :
    ∃ u, Segment c.base c.caller t (prepare c k) u ∧ Live c p s u 20 ∧
      Loop c k u ∧ u.mem = (storeWord p s (c.state+word usage) (word (c.q.used-k.size))).mem := by
  have fit := (e.valid.allocated _ eq).1
  have le := (e.valid.allocated _ eq).2.2
  have ss := fixed e.valid (i := 1464) (by decide) (by decide)
  have sc := fixed e.valid (i := 1472) (by decide) (by decide)
  have su := fixed e.valid (i := usage) (by decide) (by decide)
  have so := slotTag e.valid fit.2.2.2.2
  have a := e.inputs.2
  rw [inputFields,eq,←sameRead p m] at a
  have rs := a.append.1.cons.1
  have ru := a.append.1.cons.2.cons.2.cons.1
  have ro := a.append.1.cons.2.cons.2.cons.2.cons.1
  have rc := (law e t _ _ (word (c.q.used-k.size)) su sc (by decide)).trans a.append.1.cons.2.cons.1
  have addr2 : (c.state) + sign_extend (m := 64) (1464#12) = c.state+word 1464 := rfl
  let t3 := advanceRegister c.base 2 t .x12 (word c.q.start)
  obtain ⟨h2,l3⟩ := l2.load (j := 3) (word := word c.q.start) (ptr := c.state) (a := c.state+word 1464) e
    (.Regidx 10) (.Regidx 12) 1464 .x12 (fun w => w) rfl ⟨rfl,Or.inr ⟨_, ss,rfl⟩⟩
    (aligned_offset _ _ e.stateAligned ss.1) addr2 (reg10 _ _ ((prepare_read (by decide)).trans base))
    (rs) put12 rfl (by decide) rfl
  have edge2 : Recorded c (event c.base 2 (some (c.state+word 1464,8))) t t3 := by
    apply h2.recorded
    change event c.base 2 ((t.regs.get? .x10).map (fun x => (x + sign_extend (m := 64) (1464#12),8))) = _
    rw [base]
    simp only [Option.map_some,addr2]
  have r3_10 : t3.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans base
  have r3_12 : t3.regs.get? .x12 = some (word c.q.start) := advance_known _ _ _ _ _ (by decide)
  have r3_13 : t3.regs.get? .x13 = some (word (c.q.start+k.pos+16)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans offset
  let t4 := advanceRegister c.base 3 t3 .x13 (word (c.q.start+k.pos+16) - word c.q.start)
  have ex3 := Observed.RISCV64.execute_sub (prepared c.base 3 t3) _ (.Regidx 12) (.Regidx 13) (.Regidx 13) (word (c.q.start+k.pos+16)) (word c.q.start)
    (reg13 _ _ ((prepare_read (by decide)).trans r3_13)) (reg12 _ _ ((prepare_read (by decide)).trans r3_12)) (put13 _ _)
  obtain ⟨h3,l4⟩ := l3.writeReg (j := 4) e .x13 (word (c.q.start+k.pos+16) - word c.q.start) rfl (by decide) rfl ex3
  have edge3 : Recorded c (event c.base 3) t3 t4 := h3.recorded rfl
  have r4_10 : t4.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r3_10
  have r4_12 : t4.regs.get? .x12 = some (word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r3_12
  have r4_13 : t4.regs.get? .x13 = some (word (c.q.start+k.pos+16) - word c.q.start) := advance_known _ _ _ _ _ (by decide)
  let t5 := advanceRegister c.base 4 t4 .x13 (word k.pos)
  have ex4 := Observed.RISCV64.execute_addi (prepared c.base 4 t4) _ (.Regidx 13) (.Regidx 13) (-16#12) (word (c.q.start+k.pos+16) - word c.q.start)
    (reg13 _ _ ((prepare_read (by decide)).trans r4_13)) (put13 _ _)
  have val4 : (word (c.q.start+k.pos+16) - word c.q.start) + sign_extend (m := 64) (-16#12) = word k.pos := movePos _ _
  rw [val4] at ex4
  obtain ⟨h4,l5⟩ := l4.writeReg (j := 5) e .x13 (word k.pos) rfl (by decide) rfl ex4
  have edge4 : Recorded c (event c.base 4) t4 t5 := h4.recorded rfl
  have r5_10 : t5.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r4_10
  have r5_12 : t5.regs.get? .x12 = some (word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r4_12
  have r5_13 : t5.regs.get? .x13 = some (word k.pos) := advance_known _ _ _ _ _ (by decide)
  let t6 := advanceRegister c.base 5 t5 .x12 (c.state+word c.q.start)
  have ex5 := Observed.RISCV64.execute_add (prepared c.base 5 t5) _ (.Regidx 12) (.Regidx 10) (.Regidx 12) (c.state) (word c.q.start)
    (reg10 _ _ ((prepare_read (by decide)).trans r5_10)) (reg12 _ _ ((prepare_read (by decide)).trans r5_12)) (put12 _ _)
  obtain ⟨h5,l6⟩ := l5.writeReg (j := 6) e .x12 (c.state+word c.q.start) rfl (by decide) rfl ex5
  have edge5 : Recorded c (event c.base 5) t5 t6 := h5.recorded rfl
  have r6_10 : t6.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r5_10
  have r6_12 : t6.regs.get? .x12 = some (c.state+word c.q.start) := advance_known _ _ _ _ _ (by decide)
  have r6_13 : t6.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r5_13
  let t7 := advanceRegister c.base 6 t6 .x6 (c.state+word (c.q.start+k.pos))
  have ex6 := Observed.RISCV64.execute_add (prepared c.base 6 t6) _ (.Regidx 13) (.Regidx 12) (.Regidx 6) (c.state+word c.q.start) (word k.pos)
    (reg12 _ _ ((prepare_read (by decide)).trans r6_12)) (reg13 _ _ ((prepare_read (by decide)).trans r6_13)) (put6 _ _)
  have val6 : (c.state+word c.q.start) + (word k.pos) = c.state+word (c.q.start+k.pos) := plus _ _ _
  rw [val6] at ex6
  obtain ⟨h6,l7⟩ := l6.writeReg (j := 7) e .x6 (c.state+word (c.q.start+k.pos)) rfl (by decide) rfl ex6
  have edge6 : Recorded c (event c.base 6) t6 t7 := h6.recorded rfl
  have r7_6 : t7.regs.get? .x6 = some (c.state+word (c.q.start+k.pos)) := advance_known _ _ _ _ _ (by decide)
  have r7_10 : t7.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r6_10
  have r7_12 : t7.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r6_12
  have r7_13 : t7.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r6_13
  have addr7 : (c.state+word (c.q.start+k.pos)) + sign_extend (m := 64) (0#12) = c.state+word (c.q.start+k.pos) := (BitVec.add_zero _)
  let t8 := advanceRegister c.base 7 t7 .x16 (word k.order)
  obtain ⟨h7,l8⟩ := l7.load (j := 8) (word := word k.order) (ptr := c.state+word (c.q.start+k.pos)) (a := c.state+word (c.q.start+k.pos)) e
    (.Regidx 6) (.Regidx 16) 0 .x16 (fun w => w) rfl ⟨rfl,Or.inr ⟨_, so,rfl⟩⟩
    (aligned_offset _ _ e.stateAligned so.1) addr7 (reg6 _ _ ((prepare_read (by decide)).trans r7_6))
    (ro) put16 rfl (by decide) rfl
  have edge7 : Recorded c (event c.base 7 (some (c.state+word (c.q.start+k.pos),8))) t7 t8 := by
    apply h7.recorded
    change event c.base 7 ((t7.regs.get? .x6).map (fun x => (x + sign_extend (m := 64) (0#12),8))) = _
    rw [r7_6]
    simp only [Option.map_some,addr7]
  have r8_10 : t8.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r7_10
  have r8_12 : t8.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r7_12
  have r8_13 : t8.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r7_13
  have r8_16 : t8.regs.get? .x16 = some (word k.order) := advance_known _ _ _ _ _ (by decide)
  let t9 := advanceRegister c.base 8 t8 .x14 (1#64)
  have ex8 := Observed.RISCV64.execute_addi (prepared c.base 8 t8) _ (.Regidx 0) (.Regidx 14) (1#12) (0#64)
    (by rfl) (put14 _ _)
  obtain ⟨h8,l9⟩ := l8.writeReg (j := 9) e .x14 (1#64) rfl (by decide) rfl ex8
  have edge8 : Recorded c (event c.base 8) t8 t9 := h8.recorded rfl
  have r9_10 : t9.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r8_10
  have r9_12 : t9.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r8_12
  have r9_13 : t9.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r8_13
  have r9_14 : t9.regs.get? .x14 = some (1#64) := advance_known _ _ _ _ _ (by decide)
  have r9_16 : t9.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r8_16
  let t10 := advanceRegister c.base 9 t9 .x14 (word k.size)
  have ex9 := VarintGet.RISCV64.execute_sll (prepared c.base 9 t9) _ (.Regidx 16) (.Regidx 14) (.Regidx 14) (1#64) (word k.order)
    (reg14 _ _ ((prepare_read (by decide)).trans r9_14)) (reg16 _ _ ((prepare_read (by decide)).trans r9_16)) (put14 _ _)
  have val9 : (1#64) <<< ((word k.order).toNat % 64) = word k.size := blockSize e.valid fit
  rw [val9] at ex9
  obtain ⟨h9,l10⟩ := l9.writeReg (j := 10) e .x14 (word k.size) rfl (by decide) rfl ex9
  have edge9 : Recorded c (event c.base 9) t9 t10 := h9.recorded rfl
  have r10_10 : t10.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r9_10
  have r10_12 : t10.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r9_12
  have r10_13 : t10.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r9_13
  have r10_14 : t10.regs.get? .x14 = some (word k.size) := advance_known _ _ _ _ _ (by decide)
  have r10_16 : t10.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r9_16
  have addr10 : (c.state) + sign_extend (m := 64) (1976#12) = c.state+word usage := rfl
  let t11 := advanceRegister c.base 10 t10 .x7 (word c.q.used)
  obtain ⟨h10,l11⟩ := l10.load (j := 11) (word := word c.q.used) (ptr := c.state) (a := c.state+word usage) e
    (.Regidx 10) (.Regidx 7) 1976 .x7 (fun w => w) rfl ⟨rfl,Or.inr ⟨_, su,rfl⟩⟩
    (aligned_offset _ _ e.stateAligned su.1) addr10 (reg10 _ _ ((prepare_read (by decide)).trans r10_10))
    (ru) put7 rfl (by decide) rfl
  have edge10 : Recorded c (event c.base 10 (some (c.state+word usage,8))) t10 t11 := by
    apply h10.recorded
    change event c.base 10 ((t10.regs.get? .x10).map (fun x => (x + sign_extend (m := 64) (1976#12),8))) = _
    rw [r10_10]
    simp only [Option.map_some,addr10]
  have r11_7 : t11.regs.get? .x7 = some (word c.q.used) := advance_known _ _ _ _ _ (by decide)
  have r11_10 : t11.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r10_10
  have r11_12 : t11.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r10_12
  have r11_13 : t11.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r10_13
  have r11_14 : t11.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r10_14
  have r11_16 : t11.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r10_16
  let t12 := advanceRegister c.base 11 t11 .x7 (word (c.q.used-k.size))
  have ex11 := Observed.RISCV64.execute_sub (prepared c.base 11 t11) _ (.Regidx 14) (.Regidx 7) (.Regidx 7) (word c.q.used) (word k.size)
    (reg7 _ _ ((prepare_read (by decide)).trans r11_7)) (reg14 _ _ ((prepare_read (by decide)).trans r11_14)) (put7 _ _)
  have val11 : (word c.q.used) - (word k.size) = word (c.q.used-k.size) := remaining le
  rw [val11] at ex11
  obtain ⟨h11,l12⟩ := l11.writeReg (j := 12) e .x7 (word (c.q.used-k.size)) rfl (by decide) rfl ex11
  have edge11 : Recorded c (event c.base 11) t11 t12 := h11.recorded rfl
  have r12_7 : t12.regs.get? .x7 = some (word (c.q.used-k.size)) := advance_known _ _ _ _ _ (by decide)
  have r12_10 : t12.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r11_10
  have r12_12 : t12.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r11_12
  have r12_13 : t12.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r11_13
  have r12_14 : t12.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r11_14
  have r12_16 : t12.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r11_16
  have addr12 : (c.state) + sign_extend (m := 64) (1976#12) = c.state+word usage := rfl
  let t13 := storeAdvanced p c.base 12 t12 (c.state+word usage) (word (c.q.used-k.size))
  obtain ⟨h12,l13⟩ := l12.store (j := 13) (word := word (c.q.used-k.size)) (ptr := c.state) (a := c.state+word usage) e
    (.Regidx 7) (.Regidx 10) 1976 rfl ⟨_, su,rfl⟩
    (aligned_offset _ _ e.stateAligned su.1) addr12 (reg10 _ _ ((prepare_read (by decide)).trans r12_10)) (reg7 _ _ ((prepare_read (by decide)).trans r12_7)) rfl
  have edge12 : Recorded c (event c.base 12 (some (c.state+word usage,8))) t12 t13 := by
    apply h12.recorded
    change event c.base 12 ((t12.regs.get? .x10).map (fun x => (x + sign_extend (m := 64) (1976#12),8))) = _
    rw [r12_10]
    simp only [Option.map_some,addr12]
  have r13_10 : t13.regs.get? .x10 = some (c.state) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r12_10
  have r13_12 : t13.regs.get? .x12 = some (c.state+word c.q.start) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r12_12
  have r13_13 : t13.regs.get? .x13 = some (word k.pos) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r12_13
  have r13_14 : t13.regs.get? .x14 = some (word k.size) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r12_14
  have r13_16 : t13.regs.get? .x16 = some (word k.order) := (store_other _ _ _ _ _ _ _ (by decide) (by decide)).trans r12_16
  have addr13 : (c.state) + sign_extend (m := 64) (1472#12) = c.state+word 1472 := rfl
  let t14 := advanceRegister c.base 13 t13 .x15 (word c.q.capacity)
  obtain ⟨h13,l14⟩ := l13.load (j := 14) (word := word c.q.capacity) (ptr := c.state) (a := c.state+word 1472) e
    (.Regidx 10) (.Regidx 15) 1472 .x15 (fun w => w) rfl ⟨rfl,Or.inr ⟨_, sc,rfl⟩⟩
    (aligned_offset _ _ e.stateAligned sc.1) addr13 (reg10 _ _ ((prepare_read (by decide)).trans r13_10))
    (rc) put15 rfl (by decide) rfl
  have edge13 : Recorded c (event c.base 13 (some (c.state+word 1472,8))) t13 t14 := by
    apply h13.recorded
    change event c.base 13 ((t13.regs.get? .x10).map (fun x => (x + sign_extend (m := 64) (1472#12),8))) = _
    rw [r13_10]
    simp only [Option.map_some,addr13]
  have r14_10 : t14.regs.get? .x10 = some (c.state) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r13_10
  have r14_12 : t14.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r13_12
  have r14_13 : t14.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r13_13
  have r14_14 : t14.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r13_14
  have r14_15 : t14.regs.get? .x15 = some (word c.q.capacity) := advance_known _ _ _ _ _ (by decide)
  have r14_16 : t14.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r13_16
  let t15 := advanceRegister c.base 14 t14 .x17 (c.state+word 1592)
  have ex14 := Observed.RISCV64.execute_addi (prepared c.base 14 t14) _ (.Regidx 10) (.Regidx 17) (1592#12) (c.state)
    (reg10 _ _ ((prepare_read (by decide)).trans r14_10)) (put17 _ _)
  obtain ⟨h14,l15⟩ := l14.writeReg (j := 15) e .x17 (c.state+word 1592) rfl (by decide) rfl ex14
  have edge14 : Recorded c (event c.base 14) t14 t15 := h14.recorded rfl
  have r15_12 : t15.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r14_12
  have r15_13 : t15.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r14_13
  have r15_14 : t15.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r14_14
  have r15_15 : t15.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r14_15
  have r15_16 : t15.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r14_16
  have r15_17 : t15.regs.get? .x17 = some (c.state+word 1592) := advance_known _ _ _ _ _ (by decide)
  let t16 := advanceRegister c.base 15 t15 .x6 (word (8*k.order))
  have ex15 := execute_slli3 (prepared c.base 15 t15) _ (.Regidx 16) (.Regidx 6) (word k.order)
    (reg16 _ _ ((prepare_read (by decide)).trans r15_16)) (put6 _ _)
  have val15 : (word k.order) <<< (3 : Nat) = word (8*k.order) := timesEight _
  rw [val15] at ex15
  obtain ⟨h15,l16⟩ := l15.writeReg (j := 16) e .x6 (word (8*k.order)) rfl (by decide) rfl ex15
  have edge15 : Recorded c (event c.base 15) t15 t16 := h15.recorded rfl
  have r16_6 : t16.regs.get? .x6 = some (word (8*k.order)) := advance_known _ _ _ _ _ (by decide)
  have r16_12 : t16.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_12
  have r16_13 : t16.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_13
  have r16_14 : t16.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_14
  have r16_15 : t16.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_15
  have r16_16 : t16.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_16
  have r16_17 : t16.regs.get? .x17 = some (c.state+word 1592) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r15_17
  let t17 := advanceRegister c.base 16 t16 .x17 (c.state+word (head k.order))
  have ex16 := Observed.RISCV64.execute_add (prepared c.base 16 t16) _ (.Regidx 6) (.Regidx 17) (.Regidx 17) (c.state+word 1592) (word (8*k.order))
    (reg17 _ _ ((prepare_read (by decide)).trans r16_17)) (reg6 _ _ ((prepare_read (by decide)).trans r16_6)) (put17 _ _)
  have val16 : (c.state+word 1592) + (word (8*k.order)) = c.state+word (head k.order) := plus _ _ _
  rw [val16] at ex16
  obtain ⟨h16,l17⟩ := l16.writeReg (j := 17) e .x17 (c.state+word (head k.order)) rfl (by decide) rfl ex16
  have edge16 : Recorded c (event c.base 16) t16 t17 := h16.recorded rfl
  have r17_12 : t17.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_12
  have r17_13 : t17.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_13
  have r17_14 : t17.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_14
  have r17_15 : t17.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_15
  have r17_16 : t17.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r16_16
  have r17_17 : t17.regs.get? .x17 = some (c.state+word (head k.order)) := advance_known _ _ _ _ _ (by decide)
  let t18 := advanceRegister c.base 17 t17 .x11 (1#64)
  have ex17 := Observed.RISCV64.execute_addi (prepared c.base 17 t17) _ (.Regidx 0) (.Regidx 11) (1#12) (0#64)
    (by rfl) (put11 _ _)
  obtain ⟨h17,l18⟩ := l17.writeReg (j := 18) e .x11 (1#64) rfl (by decide) rfl ex17
  have edge17 : Recorded c (event c.base 17) t17 t18 := h17.recorded rfl
  have r18_11 : t18.regs.get? .x11 = some (1#64) := advance_known _ _ _ _ _ (by decide)
  have r18_12 : t18.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_12
  have r18_13 : t18.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_13
  have r18_14 : t18.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_14
  have r18_15 : t18.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_15
  have r18_16 : t18.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_16
  have r18_17 : t18.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r17_17
  let t19 := advanceRegister c.base 18 t18 .x11 (flag)
  have ex18 := execute_slli32 (prepared c.base 18 t18) _ (.Regidx 11) (.Regidx 11) (1#64)
    (reg11 _ _ ((prepare_read (by decide)).trans r18_11)) (put11 _ _)
  obtain ⟨h18,l19⟩ := l18.writeReg (j := 19) e .x11 (flag) rfl (by decide) rfl ex18
  have edge18 : Recorded c (event c.base 18) t18 t19 := h18.recorded rfl
  have r19_11 : t19.regs.get? .x11 = some (flag) := advance_known _ _ _ _ _ (by decide)
  have r19_12 : t19.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r18_12
  have r19_13 : t19.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r18_13
  have r19_14 : t19.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r18_14
  have r19_15 : t19.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r18_15
  have r19_16 : t19.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r18_16
  have r19_17 : t19.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r18_17
  let t20 := advanceRegister c.base 19 t19 .x30 (nilLink)
  have ex19 := Observed.RISCV64.execute_addi (prepared c.base 19 t19) _ (.Regidx 0) (.Regidx 30) (-1#12) (0#64)
    (by rfl) (put30 _ _)
  obtain ⟨h19,l20⟩ := l19.writeReg (j := 20) e .x30 (nilLink) rfl (by decide) rfl ex19
  have edge19 : Recorded c (event c.base 19) t19 t20 := h19.recorded rfl
  have r20_11 : t20.regs.get? .x11 = some (flag) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_11
  have r20_12 : t20.regs.get? .x12 = some (c.state+word c.q.start) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_12
  have r20_13 : t20.regs.get? .x13 = some (word k.pos) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_13
  have r20_14 : t20.regs.get? .x14 = some (word k.size) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_14
  have r20_15 : t20.regs.get? .x15 = some (word c.q.capacity) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_15
  have r20_16 : t20.regs.get? .x16 = some (word k.order) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_16
  have r20_17 : t20.regs.get? .x17 = some (c.state+word (head k.order)) := (advance_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans r19_17
  have r20_30 : t20.regs.get? .x30 = some (nilLink) := advance_known _ _ _ _ _ (by decide)
  refine ⟨t20,?_,l20,?_⟩
  · exact edge2 (edge3 (edge4 (edge5 (edge6 (edge7 (edge8 (edge9 (edge10 (edge11 (edge12 (edge13 (edge14 (edge15 (edge16 (edge17 (edge18 (edge19 (.done _))))))))))))))))))
  exact ⟨⟨⟨r20_12,r20_14,r20_15,r20_16,r20_17,r20_11,r20_30⟩,r20_13⟩,sameWrites p c.state m [(usage,word (c.q.used-k.size))]⟩

end Libp2p.HeapFree.RISCV64
