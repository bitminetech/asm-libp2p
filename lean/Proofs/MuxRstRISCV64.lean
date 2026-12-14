import Proofs.MuxRstRISCV64Support

namespace Libp2p.MuxRst.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr aligned_offset)
open Libp2p.ShellSize.RISCV64 (execute_addi execute_add)

private theorem readPrepared {base : Address} {m t : Machine} {i : Fin 12} {r : Register}
    {value : RegisterType r} (regs : m.regs = (prepared base i t).regs)
    (different : r ≠ .nextPC) (previous : t.regs.get? r = some value) :
    m.regs.get? r = some value := by
  rw [regs, prepared, read_put_other _ _ _ _ different]
  exact previous

private theorem slot_sum (c : Call) :
    c.state + 8#64 + (c.count <<< 2) = c.slotAddress := by
  rw [BitVec.add_assoc, BitVec.shiftLeft_eq_mul_twoPow]
  unfold Call.slotAddress slotOffset
  rw [BitVec.ofNat_add, BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.mul_comm]
  rfl

private theorem stored_slot_regs (base physical : Address) (value : BitVec 32) (i : Fin 12) (t : Machine)
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (storedSlot base physical value i t).regs.get? r = t.regs.get? r := by
  unfold storedSlot
  rw [read_put_other _ _ _ _ pc]
  change (prepared base i t).regs.get? r = _
  exact read_put_other _ _ _ _ next

theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0)) (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s ((path c).map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = (resultState c p s).mem := by
  let t0 := s
  let reset := c.reset.setWidth 64
  have stable0 := Stable.refl p s
  have image0 := loaded
  have mem0 : t0.mem = s.mem := rfl
  have reg0_10 := b.initialState
  have reg0_11 := b.initialInput
  obtain ⟨t1, state1⟩ : ∃ t, t = writeAdvanced c.base 0 t0 .x12 c.count := ⟨_, rfl⟩
  have step0 : ClosedSingle c p 0 t0 t1 := by
    rw [state1]
    apply closedLoad b stable0 image0 0 pc0 0 (.Regidx 10) (.Regidx 12) .x12 (by decide)
      rfl c.state c.state (BitVec.add_zero _) .count c.count b.countWord c.count
    · intro m regs; exact readR10 m _ (readPrepared regs (by decide) reg0_10)
    · intro m; rfl
  have event0 : observe c.base (siteAt 0) t0 = expectedEvent c 0 := by
      change Observation.mk _ _ ((t0.regs.get? .x10).map fun ptr => (false, ptr, 8)) = _
      rw [reg0_10]
      rfl
  have stable1 : Stable p s t1 := by
    rw [state1]; exact stable_write stable0 c.base 0 .x12 c.count (by decide)
  have image1 : ImageMapped (p.view t1) c.base := by
    rw [state1]; exact imageAfterWrite 0 .x12 c.count image0
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by
    rw [state1]; exact pc_after 0 1 t0 .x12 c.count (by decide)
  have mem1 : t1.mem = s.mem := by rw [state1]; exact mem0
  have reg1_10 : t1.regs.get? .x10 = some c.state := by
    rw [state1]; exact (readAdvancedOther c.base 0 t0 .x12 .x10 c.count (by decide) (by decide) (by decide)).trans reg0_10
  have reg1_11 : t1.regs.get? .x11 = some c.input := by
    rw [state1]; exact (readAdvancedOther c.base 0 t0 .x12 .x11 c.count (by decide) (by decide) (by decide)).trans reg0_11
  have reg1_12 : t1.regs.get? .x12 = some c.count := by
    rw [state1]; exact readAdvancedSame c.base 0 t0 .x12 c.count (by decide)
  obtain ⟨t2, state2⟩ : ∃ t, t = writeAdvanced c.base 1 t1 .x13 6 := ⟨_, rfl⟩
  have step1 : ClosedSingle c p 1 t1 t2 := by
    rw [state2]
    apply closedWrite b stable1 image1 1 pc1 .x13 6 (by decide)
    intro m _
    exact execute_addi m _ (.Regidx 0) (.Regidx 13) 6 0 rfl rfl
  have event1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := rfl
  have stable2 : Stable p s t2 := by
    rw [state2]; exact stable_write stable1 c.base 1 .x13 6 (by decide)
  have image2 : ImageMapped (p.view t2) c.base := by
    rw [state2]; exact imageAfterWrite 1 .x13 6 image1
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by
    rw [state2]; exact pc_after 1 2 t1 .x13 6 (by decide)
  have mem2 : t2.mem = s.mem := by rw [state2]; exact mem1
  have reg2_10 : t2.regs.get? .x10 = some c.state := by
    rw [state2]; exact (readAdvancedOther c.base 1 t1 .x13 .x10 6 (by decide) (by decide) (by decide)).trans reg1_10
  have reg2_11 : t2.regs.get? .x11 = some c.input := by
    rw [state2]; exact (readAdvancedOther c.base 1 t1 .x13 .x11 6 (by decide) (by decide) (by decide)).trans reg1_11
  have reg2_12 : t2.regs.get? .x12 = some c.count := by
    rw [state2]; exact (readAdvancedOther c.base 1 t1 .x13 .x12 6 (by decide) (by decide) (by decide)).trans reg1_12
  have reg2_13 : t2.regs.get? .x13 = some 6#64 := by
    rw [state2]; exact readAdvancedSame c.base 1 t1 .x13 6 (by decide)
  have branch (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 2 t2).regs) :
      (executeScalar (siteAt 2).scalar).run m = .ok (.Retire_Success ())
        (if c.count.toNat < (6#64).toNat then m else put m .nextPC (sitePC c.base 10)) := by
    have target : sitePC c.base 2 + sign_extend (m := 64) 24#13 = sitePC c.base 10 := by
      unfold sitePC; rw [BitVec.add_assoc]; rfl
    exact execute_bgeu m (sitePC c.base 2) c.count 6 (.Regidx 12) (.Regidx 13) 24 _
      (readPrepared regs (by decide) pc2)
      (readR12 m _ (readPrepared regs (by decide) reg2_12))
      (readR13 m _ (readPrepared regs (by decide) reg2_13))
      target (aligned_offset c.base b.even 28 (by decide)) (b.profile m st).1
  have event2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := rfl
  by_cases fits : hasRoom c.count = true
  · have below : c.count.toNat < (6#64).toNat := count_lt_capacity fits
    obtain ⟨t3, state3⟩ : ∃ t, t = fallthrough c.base 2 t2 := ⟨_, rfl⟩
    have step2 : ClosedSingle c p 2 t2 t3 := by
      rw [state3]
      apply closedFall b stable2 image2 2 pc2
      intro m st regs
      simpa only [if_pos below] using branch m st regs
    have stable3 : Stable p s t3 := by
      rw [state3]; exact stable_fallthrough stable2 c.base 2
    have image3 : ImageMapped (p.view t3) c.base := by
      rw [state3]; exact image2
    have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by
      rw [state3, ← next_pc c.base 2 3 (by decide)]; exact read_put _ _ _
    have mem3 : t3.mem = s.mem := by rw [state3]; exact mem2
    have reg3_10 : t3.regs.get? .x10 = some c.state := by
      rw [state3]; exact (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .PC)).trans ((read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).trans reg2_10)
    have reg3_11 : t3.regs.get? .x11 = some c.input := by
      rw [state3]; exact (read_put_other _ _ _ _ (by decide : Register.x11 ≠ .PC)).trans ((read_put_other _ _ _ _ (by decide : Register.x11 ≠ .nextPC)).trans reg2_11)
    have reg3_12 : t3.regs.get? .x12 = some c.count := by
      rw [state3]; exact (read_put_other _ _ _ _ (by decide : Register.x12 ≠ .PC)).trans ((read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)).trans reg2_12)
    have data3 : mappedBytes (p.view t3) c.input 4 = c.reset := by
      rw [MemStable.view (p := p) mem3]
      exact b.resetWord
    obtain ⟨t4, state4⟩ : ∃ t, t = writeAdvanced c.base 3 t3 .x11 reset := ⟨_, rfl⟩
    have step3 : ClosedSingle c p 3 t3 t4 := by
      rw [state4]
      apply closedLoad32 b stable3 image3 3 pc3 0 (.Regidx 11) (.Regidx 11) .x11 (by decide)
        rfl c.input c.input (BitVec.add_zero _) .input c.reset data3 reset
      · intro m regs; exact readR11 m _ (readPrepared regs (by decide) reg3_11)
      · intro m; rfl
    have event3 : observe c.base (siteAt 3) t3 = expectedEvent c 3 := by
      change Observation.mk _ _ ((t3.regs.get? .x11).map fun ptr => (false, ptr, 4)) = _
      rw [reg3_11]
      rfl
    have stable4 : Stable p s t4 := by
      rw [state4]; exact stable_write stable3 c.base 3 .x11 reset (by decide)
    have image4 : ImageMapped (p.view t4) c.base := by
      rw [state4]; exact imageAfterWrite 3 .x11 reset image3
    have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by
      rw [state4]; exact pc_after 3 4 t3 .x11 reset (by decide)
    have mem4 : t4.mem = s.mem := by rw [state4]; exact mem3
    have reg4_10 : t4.regs.get? .x10 = some c.state := by
      rw [state4]; exact (readAdvancedOther c.base 3 t3 .x11 .x10 reset (by decide) (by decide) (by decide)).trans reg3_10
    have reg4_11 : t4.regs.get? .x11 = some reset := by
      rw [state4]; exact readAdvancedSame c.base 3 t3 .x11 reset (by decide)
    have reg4_12 : t4.regs.get? .x12 = some c.count := by
      rw [state4]; exact (readAdvancedOther c.base 3 t3 .x11 .x12 reset (by decide) (by decide) (by decide)).trans reg3_12
    obtain ⟨t5, state5⟩ : ∃ t, t = writeAdvanced c.base 4 t4 .x13 (c.state + 8#64) := ⟨_, rfl⟩
    have step4 : ClosedSingle c p 4 t4 t5 := by
      rw [state5]
      apply closedWrite b stable4 image4 4 pc4 .x13 (c.state + 8#64) (by decide)
      intro m regs
      exact execute_addi m _ (.Regidx 10) (.Regidx 13) 8 c.state
        (readR10 m _ (readPrepared regs (by decide) reg4_10)) rfl
    have event4 : observe c.base (siteAt 4) t4 = expectedEvent c 4 := rfl
    have stable5 : Stable p s t5 := by
      rw [state5]; exact stable_write stable4 c.base 4 .x13 (c.state + 8#64) (by decide)
    have image5 : ImageMapped (p.view t5) c.base := by
      rw [state5]; exact imageAfterWrite 4 .x13 (c.state + 8#64) image4
    have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by
      rw [state5]; exact pc_after 4 5 t4 .x13 (c.state + 8#64) (by decide)
    have mem5 : t5.mem = s.mem := by rw [state5]; exact mem4
    have reg5_10 : t5.regs.get? .x10 = some c.state := by
      rw [state5]; exact (readAdvancedOther c.base 4 t4 .x13 .x10 (c.state + 8#64) (by decide) (by decide) (by decide)).trans reg4_10
    have reg5_11 : t5.regs.get? .x11 = some reset := by
      rw [state5]; exact (readAdvancedOther c.base 4 t4 .x13 .x11 (c.state + 8#64) (by decide) (by decide) (by decide)).trans reg4_11
    have reg5_12 : t5.regs.get? .x12 = some c.count := by
      rw [state5]; exact (readAdvancedOther c.base 4 t4 .x13 .x12 (c.state + 8#64) (by decide) (by decide) (by decide)).trans reg4_12
    have reg5_13 : t5.regs.get? .x13 = some (c.state + 8#64) := by
      rw [state5]; exact readAdvancedSame c.base 4 t4 .x13 (c.state + 8#64) (by decide)
    obtain ⟨t6, state6⟩ : ∃ t, t = writeAdvanced c.base 5 t5 .x14 (c.count <<< 2) := ⟨_, rfl⟩
    have step5 : ClosedSingle c p 5 t5 t6 := by
      rw [state6]
      apply closedWrite b stable5 image5 5 pc5 .x14 (c.count <<< 2) (by decide)
      intro m regs
      exact shift_left m (.Regidx 12) (.Regidx 14) 2 c.count
        (readR12 m _ (readPrepared regs (by decide) reg5_12)) _ rfl
    have event5 : observe c.base (siteAt 5) t5 = expectedEvent c 5 := rfl
    have stable6 : Stable p s t6 := by
      rw [state6]; exact stable_write stable5 c.base 5 .x14 (c.count <<< 2) (by decide)
    have image6 : ImageMapped (p.view t6) c.base := by
      rw [state6]; exact imageAfterWrite 5 .x14 (c.count <<< 2) image5
    have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by
      rw [state6]; exact pc_after 5 6 t5 .x14 (c.count <<< 2) (by decide)
    have mem6 : t6.mem = s.mem := by rw [state6]; exact mem5
    have reg6_10 : t6.regs.get? .x10 = some c.state := by
      rw [state6]; exact (readAdvancedOther c.base 5 t5 .x14 .x10 (c.count <<< 2) (by decide) (by decide) (by decide)).trans reg5_10
    have reg6_11 : t6.regs.get? .x11 = some reset := by
      rw [state6]; exact (readAdvancedOther c.base 5 t5 .x14 .x11 (c.count <<< 2) (by decide) (by decide) (by decide)).trans reg5_11
    have reg6_12 : t6.regs.get? .x12 = some c.count := by
      rw [state6]; exact (readAdvancedOther c.base 5 t5 .x14 .x12 (c.count <<< 2) (by decide) (by decide) (by decide)).trans reg5_12
    have reg6_13 : t6.regs.get? .x13 = some (c.state + 8#64) := by
      rw [state6]; exact (readAdvancedOther c.base 5 t5 .x14 .x13 (c.count <<< 2) (by decide) (by decide) (by decide)).trans reg5_13
    have reg6_14 : t6.regs.get? .x14 = some (c.count <<< 2) := by
      rw [state6]; exact readAdvancedSame c.base 5 t5 .x14 (c.count <<< 2) (by decide)
    obtain ⟨t7, state7⟩ : ∃ t, t = writeAdvanced c.base 6 t6 .x13 c.slotAddress := ⟨_, rfl⟩
    have step6 : ClosedSingle c p 6 t6 t7 := by
      rw [state7]
      apply closedWrite b stable6 image6 6 pc6 .x13 c.slotAddress (by decide)
      intro m regs
      apply execute_add m (.Regidx 13) (.Regidx 14) (.Regidx 13) (c.state + 8#64) (c.count <<< 2) _
        (readR13 m _ (readPrepared regs (by decide) reg6_13))
        (readR14 m _ (readPrepared regs (by decide) reg6_14))
      rw [slot_sum]
      rfl
    have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := rfl
    have stable7 : Stable p s t7 := by
      rw [state7]; exact stable_write stable6 c.base 6 .x13 c.slotAddress (by decide)
    have image7 : ImageMapped (p.view t7) c.base := by
      rw [state7]; exact imageAfterWrite 6 .x13 c.slotAddress image6
    have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by
      rw [state7]; exact pc_after 6 7 t6 .x13 c.slotAddress (by decide)
    have mem7 : t7.mem = s.mem := by rw [state7]; exact mem6
    have reg7_10 : t7.regs.get? .x10 = some c.state := by
      rw [state7]; exact (readAdvancedOther c.base 6 t6 .x13 .x10 c.slotAddress (by decide) (by decide) (by decide)).trans reg6_10
    have reg7_11 : t7.regs.get? .x11 = some reset := by
      rw [state7]; exact (readAdvancedOther c.base 6 t6 .x13 .x11 c.slotAddress (by decide) (by decide) (by decide)).trans reg6_11
    have reg7_12 : t7.regs.get? .x12 = some c.count := by
      rw [state7]; exact (readAdvancedOther c.base 6 t6 .x13 .x12 c.slotAddress (by decide) (by decide) (by decide)).trans reg6_12
    have reg7_13 : t7.regs.get? .x13 = some c.slotAddress := by
      rw [state7]; exact readAdvancedSame c.base 6 t6 .x13 c.slotAddress (by decide)
    obtain ⟨t8, state8⟩ : ∃ t, t = storedSlot c.base (p.physical c.slotAddress) c.reset 7 t7 := ⟨_, rfl⟩
    have step7 : ClosedSingle c p 7 t7 t8 := by
      rw [state8]
      apply closedSlot b stable7 image7 pc7 fits reset (by simp [reset])
      · intro m regs; exact readR13 m _ (readPrepared regs (by decide) reg7_13)
      · intro m regs; exact readR11 m _ (readPrepared regs (by decide) reg7_11)
    have event7 : observe c.base (siteAt 7) t7 = expectedEvent c 7 := by
      change Observation.mk _ _ ((t7.regs.get? .x13).map fun ptr => (true, ptr, 4)) = _
      rw [reg7_13]
      rfl
    have stable8 : Stable p s t8 := by
      rw [state8]; exact (stable_patch_slot b (stable7.put .nextPC _ rfl) fits c.reset).put .PC _ rfl
    have image8 : ImageMapped (p.view t8) c.base := by
      rw [state8]; exact image_patched_slot b image7 c.reset
    have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by
      rw [state8, ← next_pc c.base 7 8 (by decide)]; exact read_put _ _ _
    have reg8_10 : t8.regs.get? .x10 = some c.state := by
      rw [state8]; exact (stored_slot_regs c.base _ _ 7 t7 .x10 (by decide) (by decide)).trans reg7_10
    have reg8_12 : t8.regs.get? .x12 = some c.count := by
      rw [state8]; exact (stored_slot_regs c.base _ _ 7 t7 .x12 (by decide) (by decide)).trans reg7_12
    obtain ⟨t9, state9⟩ : ∃ t, t = writeAdvanced c.base 8 t8 .x12 (nextCount c.count) := ⟨_, rfl⟩
    have step8 : ClosedSingle c p 8 t8 t9 := by
      rw [state9]
      apply closedWrite b stable8 image8 8 pc8 .x12 (nextCount c.count) (by decide)
      intro m regs
      rw [nextCount, if_pos fits]
      exact execute_addi m _ (.Regidx 12) (.Regidx 12) 1 c.count
        (readR12 m _ (readPrepared regs (by decide) reg8_12)) rfl
    have event8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := rfl
    have stable9 : Stable p s t9 := by
      rw [state9]; exact stable_write stable8 c.base 8 .x12 (nextCount c.count) (by decide)
    have image9 : ImageMapped (p.view t9) c.base := by
      rw [state9]; exact imageAfterWrite 8 .x12 (nextCount c.count) image8
    have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by
      rw [state9]; exact pc_after 8 9 t8 .x12 (nextCount c.count) (by decide)
    have reg9_10 : t9.regs.get? .x10 = some c.state := by
      rw [state9]; exact (readAdvancedOther c.base 8 t8 .x12 .x10 (nextCount c.count) (by decide) (by decide) (by decide)).trans reg8_10
    have reg9_12 : t9.regs.get? .x12 = some (nextCount c.count) := by
      rw [state9]; exact readAdvancedSame c.base 8 t8 .x12 (nextCount c.count) (by decide)
    obtain ⟨t10, state10⟩ : ∃ t, t = storedCount c.base (p.physical c.state) (nextCount c.count) 9 t9 := ⟨_, rfl⟩
    have step9 : ClosedSingle c p 9 t9 t10 := by
      rw [state10]
      apply closedCount b stable9 image9 9 pc9 (.Regidx 12) (.Regidx 10) 0 rfl
        c.state (BitVec.add_zero _) (nextCount c.count)
      · intro m regs; exact readR10 m _ (readPrepared regs (by decide) reg9_10)
      · intro m regs; exact readR12 m _ (readPrepared regs (by decide) reg9_12)
    have event9 : observe c.base (siteAt 9) t9 = expectedEvent c 9 := by
      change Observation.mk _ _ ((t9.regs.get? .x10).map fun ptr => (true, ptr, 8)) = _
      rw [reg9_10]
      rfl
    have stable10 : Stable p s t10 := by
      rw [state10]; exact (stable_patch_count b (stable9.put .nextPC _ rfl) (nextCount c.count)).put .PC _ rfl
    have image10 : ImageMapped (p.view t10) c.base := by
      rw [state10]; exact image_patched_count b image9 (nextCount c.count)
    have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by
      rw [state10, ← next_pc c.base 9 10 (by decide)]; exact read_put _ _ _
    obtain ⟨final, tail, stable, result, mem⟩ := lastTwo b stable10 image10 pc10 link
    refine ⟨final, ?_, stable, result, ?_⟩
    · have execution := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons
        (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons tail)))))))))
      simpa only [path, if_pos fits, List.map_cons, List.map_nil, event0, event1, event2,
        event3, event4, event5, event6, event7, event8, event9] using execution
    · rw [mem, state10, storedCountMemory, resultState, if_pos fits]
      apply patchWord_mem_congr
      rw [state9]
      change t8.mem = _
      rw [state8, storedSlotMemory]
      exact patchU32_mem_congr _ _ _ _ mem7
  · have full : ¬ c.count.toNat < (6#64).toNat := fun lt => fits (decide_eq_true lt)
    let t10 := jumpAdvanced c.base 2 t2 (sitePC c.base 10)
    have step2 : ClosedSingle c p 2 t2 t10 := by
      apply closedJump b stable2 image2 2 pc2 (sitePC c.base 10)
      intro m st regs
      simpa only [if_neg full] using branch m st regs
    have stable10 : Stable p s t10 := stable_branch stable2 c.base 2 (sitePC c.base 10)
    have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := read_put _ _ _
    obtain ⟨final, tail, stable, result, mem⟩ := lastTwo b stable10 image2 pc10 link
    refine ⟨final, ?_, stable, result, ?_⟩
    · simpa only [path, if_neg fits, List.map_cons, List.map_nil, event0, event1, event2]
        using step0.cons (step1.cons (step2.cons tail))
    · rw [resultState, if_neg fits]
      exact mem.trans mem2

end Libp2p.MuxRst.RISCV64
