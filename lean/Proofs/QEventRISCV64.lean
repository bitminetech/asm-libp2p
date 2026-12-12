import Proofs.QEventRISCV64Support

namespace Libp2p.QEvent.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr aligned_offset address_offset)

private theorem pc_after {base : Address} (i j : Fin 20) (t : Machine)
    (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem storedOutputMemory (base physical value : Address) (i : Fin 20) (t : Machine) :
    (storedOutput base physical value i t).mem = (patchWord t physical value).mem :=
  patchWord_mem_congr _ _ _ _ rfl

private theorem readFall (base : Address) (i : Fin 20) (t : Machine)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  simp only [fallthrough, prepared, read_put_other _ _ _ _ (Ne.symm pc),
    read_put_other _ _ _ _ (Ne.symm next)]

private theorem readR5 (m : Machine) (value : Address) (known : m.regs.get? .x5 = some value) :
    (rX_bits (.Regidx 5)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x5 _ known] <;>
    exact run_read m .x5 _ known

private theorem readR6 (m : Machine) (value : Address) (known : m.regs.get? .x6 = some value) :
    (rX_bits (.Regidx 6)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x6 _ known] <;>
    exact run_read m .x6 _ known

private theorem readR10 (m : Machine) (value : Address) (known : m.regs.get? .x10 = some value) :
    (rX_bits (.Regidx 10)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x10 _ known] <;>
    exact run_read m .x10 _ known

private theorem readR11 (m : Machine) (value : Address) (known : m.regs.get? .x11 = some value) :
    (rX_bits (.Regidx 11)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x11 _ known] <;>
    exact run_read m .x11 _ known

private theorem readR12 (m : Machine) (value : Address) (known : m.regs.get? .x12 = some value) :
    (rX_bits (.Regidx 12)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ known] <;>
    exact run_read m .x12 _ known

private theorem readR13 (m : Machine) (value : Address) (known : m.regs.get? .x13 = some value) :
    (rX_bits (.Regidx 13)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x13 _ known] <;>
    exact run_read m .x13 _ known

private theorem readR14 (m : Machine) (value : Address) (known : m.regs.get? .x14 = some value) :
    (rX_bits (.Regidx 14)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x14 _ known] <;>
    exact run_read m .x14 _ known

private theorem readR15 (m : Machine) (value : Address) (known : m.regs.get? .x15 = some value) :
    (rX_bits (.Regidx 15)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x15 _ known] <;>
    exact run_read m .x15 _ known

private theorem readR16 (m : Machine) (value : Address) (known : m.regs.get? .x16 = some value) :
    (rX_bits (.Regidx 16)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x16 _ known] <;>
    exact run_read m .x16 _ known

private theorem readR17 (m : Machine) (value : Address) (known : m.regs.get? .x17 = some value) :
    (rX_bits (.Regidx 17)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x17 _ known] <;>
    exact run_read m .x17 _ known

private theorem readPrepared {base : Address} {m t : Machine} {i : Fin 20} {r : Register}
    {value : RegisterType r} (regs : m.regs = (prepared base i t).regs)
    (different : r ≠ .nextPC) (previous : t.regs.get? r = some value) :
    m.regs.get? r = some value := by
  rw [regs, prepared, read_put_other _ _ _ _ different]
  exact previous



private theorem endAddress (c : Call) (layout : c.request.Layout) :
    c.atState c.request.offset + c.request.request.size - 8#64 = c.atState c.request.last := by
  unfold Call.atState
  rw [c.request.last_word layout]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem taggedAddress (c : Call) :
    c.atState c.request.offset + 8#64 = c.atState (c.request.offset + 8) := by
  exact address_offset _ _ _

theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0)) (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s ((path c).map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some (status c.request) ∧
      f.mem = (resultState c p s).mem := by
  let q := c.request
  let kind := q.request.kind
  let bytes := q.request.size
  let size := q.header.size
  let count := q.header.count
  let afterHeader := size - 24#64
  let room := afterHeader - count
  let offset := BitVec.ofNat 64 q.offset
  let updated := BitVec.ofNat 64 q.newCount
  let record := c.atState q.offset
  let endOfRecord := record + bytes
  have openRoom : room.toNat = q.header.size.toNat - QRoom.headerBytes - q.header.count.toNat :=
    q.room_toNat b.layout
  have adjustHeader : size + sign_extend (m := 64) (-24#12) = afterHeader := by
    change size + (-24#64) = size - 24#64
    rw [BitVec.sub_eq_add_neg]
  let t0 := s
  have stable0 := Stable.refl p s
  have image0 := loaded
  have mem0 : t0.mem = s.mem := rfl
  have reg0_10 := b.initialState
  have reg0_11 := b.initialInput
  have reg0_12 := b.initialOutput
  have data0 : word p t0 c.input = kind := by unfold word; rw [MemStable.view (p := p) mem0]; exact b.kindWord
  obtain ⟨t1, state1⟩ : ∃ t, t = writeAdvanced c.base 0 t0 .x13 kind := ⟨_, rfl⟩
  have step0 : ClosedSingle c p 0 t0 t1 := by
    rw [state1]
    apply closedLoad b stable0 image0 0 pc0 0 (.Regidx 11) (.Regidx 13) .x13 (by decide) rfl c.input c.input (BitVec.add_zero _) .kind kind data0 kind
    · intro m regs; exact (readR11 m _ (readPrepared regs (by decide) reg0_11))
    · intro m; rfl
  have event0 : observe c.base (siteAt 0) t0 = expectedEvent c 0 := by
    change Observation.mk _ _ ((t0.regs.get? .x11).map fun ptr => (false, ptr, 8)) = _
    rw [reg0_11]
    rfl
  have stable1 : Stable p s t1 := by rw [state1]; exact stable_write stable0 c.base 0 .x13 kind (by decide)
  have image1 : ImageMapped (p.view t1) c.base := by rw [state1]; exact imageAfterWrite 0 .x13 kind image0
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by rw [state1]; exact pc_after 0 1 t0 .x13 kind (by decide)
  have mem1 : t1.mem = s.mem := by rw [state1]; exact mem0
  have reg1_10 : t1.regs.get? .x10 = some c.state := by rw [state1]; exact (readAdvancedOther c.base 0 t0 .x13 .x10 kind (by decide) (by decide) (by decide)).trans reg0_10
  have reg1_11 : t1.regs.get? .x11 = some c.input := by rw [state1]; exact (readAdvancedOther c.base 0 t0 .x13 .x11 kind (by decide) (by decide) (by decide)).trans reg0_11
  have reg1_12 : t1.regs.get? .x12 = some c.output := by rw [state1]; exact (readAdvancedOther c.base 0 t0 .x13 .x12 kind (by decide) (by decide) (by decide)).trans reg0_12
  have reg1_13 : t1.regs.get? .x13 = some kind := by rw [state1]; exact readAdvancedSame c.base 0 t0 .x13 kind (by decide)
  have data1 : word p t1 (c.input + 8) = bytes := by unfold word; rw [MemStable.view (p := p) mem1]; exact b.sizeWord
  obtain ⟨t2, state2⟩ : ∃ t, t = writeAdvanced c.base 1 t1 .x14 bytes := ⟨_, rfl⟩
  have step1 : ClosedSingle c p 1 t1 t2 := by
    rw [state2]
    apply closedLoad b stable1 image1 1 pc1 8 (.Regidx 11) (.Regidx 14) .x14 (by decide) rfl c.input (c.input + 8) rfl .size bytes data1 bytes
    · intro m regs; exact (readR11 m _ (readPrepared regs (by decide) reg1_11))
    · intro m; rfl
  have event1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := by
    change Observation.mk _ _ ((t1.regs.get? .x11).map fun ptr => (false, ptr + 8#64, 8)) = _
    rw [reg1_11]
    rfl
  have stable2 : Stable p s t2 := by rw [state2]; exact stable_write stable1 c.base 1 .x14 bytes (by decide)
  have image2 : ImageMapped (p.view t2) c.base := by rw [state2]; exact imageAfterWrite 1 .x14 bytes image1
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by rw [state2]; exact pc_after 1 2 t1 .x14 bytes (by decide)
  have mem2 : t2.mem = s.mem := by rw [state2]; exact mem1
  have reg2_10 : t2.regs.get? .x10 = some c.state := by rw [state2]; exact (readAdvancedOther c.base 1 t1 .x14 .x10 bytes (by decide) (by decide) (by decide)).trans reg1_10
  have reg2_11 : t2.regs.get? .x11 = some c.input := by rw [state2]; exact (readAdvancedOther c.base 1 t1 .x14 .x11 bytes (by decide) (by decide) (by decide)).trans reg1_11
  have reg2_12 : t2.regs.get? .x12 = some c.output := by rw [state2]; exact (readAdvancedOther c.base 1 t1 .x14 .x12 bytes (by decide) (by decide) (by decide)).trans reg1_12
  have reg2_13 : t2.regs.get? .x13 = some kind := by rw [state2]; exact (readAdvancedOther c.base 1 t1 .x14 .x13 bytes (by decide) (by decide) (by decide)).trans reg1_13
  have reg2_14 : t2.regs.get? .x14 = some bytes := by rw [state2]; exact readAdvancedSame c.base 1 t1 .x14 bytes (by decide)
  have data2 : word p t2 (c.atState 0) = size := by unfold word; rw [MemStable.view (p := p) mem2]; exact b.extentWord
  obtain ⟨t3, state3⟩ : ∃ t, t = writeAdvanced c.base 2 t2 .x15 size := ⟨_, rfl⟩
  have step2 : ClosedSingle c p 2 t2 t3 := by
    rw [state3]
    apply closedLoad b stable2 image2 2 pc2 0 (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl c.state (c.atState 0) (by change c.state + 0#64 = c.state + 0#64; rfl) .extent size data2 size
    · intro m regs; exact (readR10 m _ (readPrepared regs (by decide) reg2_10))
    · intro m; rfl
  have event2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := by
    change Observation.mk _ _ ((t2.regs.get? .x10).map fun ptr => (false, ptr, 8)) = _
    rw [reg2_10]
    change Observation.mk _ _ (some (false, c.state, 8)) = Observation.mk _ _ (some (false, c.state + 0#64, 8))
    rw [BitVec.add_zero] <;> rfl
  have stable3 : Stable p s t3 := by rw [state3]; exact stable_write stable2 c.base 2 .x15 size (by decide)
  have image3 : ImageMapped (p.view t3) c.base := by rw [state3]; exact imageAfterWrite 2 .x15 size image2
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by rw [state3]; exact pc_after 2 3 t2 .x15 size (by decide)
  have mem3 : t3.mem = s.mem := by rw [state3]; exact mem2
  have reg3_10 : t3.regs.get? .x10 = some c.state := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x15 .x10 size (by decide) (by decide) (by decide)).trans reg2_10
  have reg3_11 : t3.regs.get? .x11 = some c.input := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x15 .x11 size (by decide) (by decide) (by decide)).trans reg2_11
  have reg3_12 : t3.regs.get? .x12 = some c.output := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x15 .x12 size (by decide) (by decide) (by decide)).trans reg2_12
  have reg3_13 : t3.regs.get? .x13 = some kind := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x15 .x13 size (by decide) (by decide) (by decide)).trans reg2_13
  have reg3_14 : t3.regs.get? .x14 = some bytes := by rw [state3]; exact (readAdvancedOther c.base 2 t2 .x15 .x14 size (by decide) (by decide) (by decide)).trans reg2_14
  have reg3_15 : t3.regs.get? .x15 = some size := by rw [state3]; exact readAdvancedSame c.base 2 t2 .x15 size (by decide)
  have data3 : word p t3 (c.atState 16) = count := by unfold word; rw [MemStable.view (p := p) mem3]; exact b.countWord
  obtain ⟨t4, state4⟩ : ∃ t, t = writeAdvanced c.base 3 t3 .x16 count := ⟨_, rfl⟩
  have step3 : ClosedSingle c p 3 t3 t4 := by
    rw [state4]
    apply closedLoad b stable3 image3 3 pc3 16 (.Regidx 10) (.Regidx 16) .x16 (by decide) rfl c.state (c.atState 16) rfl .count count data3 count
    · intro m regs; exact (readR10 m _ (readPrepared regs (by decide) reg3_10))
    · intro m; rfl
  have event3 : observe c.base (siteAt 3) t3 = expectedEvent c 3 := by
    change Observation.mk _ _ ((t3.regs.get? .x10).map fun ptr => (false, ptr + 16#64, 8)) = _
    rw [reg3_10]
    rfl
  have stable4 : Stable p s t4 := by rw [state4]; exact stable_write stable3 c.base 3 .x16 count (by decide)
  have image4 : ImageMapped (p.view t4) c.base := by rw [state4]; exact imageAfterWrite 3 .x16 count image3
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by rw [state4]; exact pc_after 3 4 t3 .x16 count (by decide)
  have mem4 : t4.mem = s.mem := by rw [state4]; exact mem3
  have reg4_10 : t4.regs.get? .x10 = some c.state := by rw [state4]; exact (readAdvancedOther c.base 3 t3 .x16 .x10 count (by decide) (by decide) (by decide)).trans reg3_10
  have reg4_11 : t4.regs.get? .x11 = some c.input := by rw [state4]; exact (readAdvancedOther c.base 3 t3 .x16 .x11 count (by decide) (by decide) (by decide)).trans reg3_11
  have reg4_12 : t4.regs.get? .x12 = some c.output := by rw [state4]; exact (readAdvancedOther c.base 3 t3 .x16 .x12 count (by decide) (by decide) (by decide)).trans reg3_12
  have reg4_13 : t4.regs.get? .x13 = some kind := by rw [state4]; exact (readAdvancedOther c.base 3 t3 .x16 .x13 count (by decide) (by decide) (by decide)).trans reg3_13
  have reg4_14 : t4.regs.get? .x14 = some bytes := by rw [state4]; exact (readAdvancedOther c.base 3 t3 .x16 .x14 count (by decide) (by decide) (by decide)).trans reg3_14
  have reg4_15 : t4.regs.get? .x15 = some size := by rw [state4]; exact (readAdvancedOther c.base 3 t3 .x16 .x15 count (by decide) (by decide) (by decide)).trans reg3_15
  have reg4_16 : t4.regs.get? .x16 = some count := by rw [state4]; exact readAdvancedSame c.base 3 t3 .x16 count (by decide)
  obtain ⟨t5, state5⟩ : ∃ t, t = writeAdvanced c.base 4 t4 .x15 afterHeader := ⟨_, rfl⟩
  have step4 : ClosedSingle c p 4 t4 t5 := by
    rw [state5]
    apply closedWrite b stable4 image4 4 pc4 .x15 afterHeader (by decide)
    intro m regs
    apply ShellSize.RISCV64.execute_addi m _ (.Regidx 15) (.Regidx 15) (-24) size (readR15 m _ (readPrepared regs (by decide) reg4_15))
    change (wX_bits (.Regidx 15) (size + sign_extend (m := 64) (-24#12))).run m = _
    rw [adjustHeader]; rfl
  have event4 : observe c.base (siteAt 4) t4 = expectedEvent c 4 := rfl
  have stable5 : Stable p s t5 := by rw [state5]; exact stable_write stable4 c.base 4 .x15 afterHeader (by decide)
  have image5 : ImageMapped (p.view t5) c.base := by rw [state5]; exact imageAfterWrite 4 .x15 afterHeader image4
  have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by rw [state5]; exact pc_after 4 5 t4 .x15 afterHeader (by decide)
  have mem5 : t5.mem = s.mem := by rw [state5]; exact mem4
  have reg5_10 : t5.regs.get? .x10 = some c.state := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x15 .x10 afterHeader (by decide) (by decide) (by decide)).trans reg4_10
  have reg5_11 : t5.regs.get? .x11 = some c.input := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x15 .x11 afterHeader (by decide) (by decide) (by decide)).trans reg4_11
  have reg5_12 : t5.regs.get? .x12 = some c.output := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x15 .x12 afterHeader (by decide) (by decide) (by decide)).trans reg4_12
  have reg5_13 : t5.regs.get? .x13 = some kind := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x15 .x13 afterHeader (by decide) (by decide) (by decide)).trans reg4_13
  have reg5_14 : t5.regs.get? .x14 = some bytes := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x15 .x14 afterHeader (by decide) (by decide) (by decide)).trans reg4_14
  have reg5_15 : t5.regs.get? .x15 = some afterHeader := by rw [state5]; exact readAdvancedSame c.base 4 t4 .x15 afterHeader (by decide)
  have reg5_16 : t5.regs.get? .x16 = some count := by rw [state5]; exact (readAdvancedOther c.base 4 t4 .x15 .x16 afterHeader (by decide) (by decide) (by decide)).trans reg4_16
  obtain ⟨t6, state6⟩ : ∃ t, t = writeAdvanced c.base 5 t5 .x15 room := ⟨_, rfl⟩
  have step5 : ClosedSingle c p 5 t5 t6 := by
    rw [state6]
    apply closedWrite b stable5 image5 5 pc5 .x15 room (by decide)
    intro m regs
    apply ShellRoom.RISCV64.execute_sub m _ (.Regidx 15) (.Regidx 16) (.Regidx 15) afterHeader count (readR15 m _ (readPrepared regs (by decide) reg5_15)) (readR16 m _ (readPrepared regs (by decide) reg5_16))
    rfl
  have event5 : observe c.base (siteAt 5) t5 = expectedEvent c 5 := rfl
  have stable6 : Stable p s t6 := by rw [state6]; exact stable_write stable5 c.base 5 .x15 room (by decide)
  have image6 : ImageMapped (p.view t6) c.base := by rw [state6]; exact imageAfterWrite 5 .x15 room image5
  have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by rw [state6]; exact pc_after 5 6 t5 .x15 room (by decide)
  have mem6 : t6.mem = s.mem := by rw [state6]; exact mem5
  have reg6_10 : t6.regs.get? .x10 = some c.state := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x15 .x10 room (by decide) (by decide) (by decide)).trans reg5_10
  have reg6_11 : t6.regs.get? .x11 = some c.input := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x15 .x11 room (by decide) (by decide) (by decide)).trans reg5_11
  have reg6_12 : t6.regs.get? .x12 = some c.output := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x15 .x12 room (by decide) (by decide) (by decide)).trans reg5_12
  have reg6_13 : t6.regs.get? .x13 = some kind := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x15 .x13 room (by decide) (by decide) (by decide)).trans reg5_13
  have reg6_14 : t6.regs.get? .x14 = some bytes := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x15 .x14 room (by decide) (by decide) (by decide)).trans reg5_14
  have reg6_15 : t6.regs.get? .x15 = some room := by rw [state6]; exact readAdvancedSame c.base 5 t5 .x15 room (by decide)
  have reg6_16 : t6.regs.get? .x16 = some count := by rw [state6]; exact (readAdvancedOther c.base 5 t5 .x15 .x16 room (by decide) (by decide) (by decide)).trans reg5_16
  have branch6 (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 6 t6).regs) :
      (executeScalar (siteAt 6).scalar).run m = .ok (.Retire_Success ())
        (if room.toNat < bytes.toNat then put m .nextPC (sitePC c.base 18) else m) := by
    have target : sitePC c.base 6 + sign_extend (m := 64) 42#13 = sitePC c.base 18 := by
      unfold sitePC; rw [BitVec.add_assoc]; rfl
    exact execute_bltu m (sitePC c.base 6) room bytes (.Regidx 15) (.Regidx 14) 42 _
      (readPrepared regs (by decide) pc6) (readR15 m _ (readPrepared regs (by decide) reg6_15)) (readR14 m _ (readPrepared regs (by decide) reg6_14))
      target (aligned_offset c.base b.even 58 (by decide)) (b.profile m st).1
  by_cases fits : c.request.enough
  ·
    have notBelow : ¬ room.toNat < bytes.toNat := by rw [openRoom]; exact Nat.not_lt.mpr fits
    obtain ⟨t7, state7⟩ : ∃ t, t = fallthrough c.base 6 t6 := ⟨_, rfl⟩
    have step6 : ClosedSingle c p 6 t6 t7 := by
      rw [state7]
      apply closedFall b stable6 image6 6 pc6 
      intro m st regs
      simpa only [if_neg notBelow] using branch6 m st regs
    have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := rfl
    have stable7 : Stable p s t7 := by rw [state7]; exact stable_fallthrough stable6 c.base 6
    have image7 : ImageMapped (p.view t7) c.base := by rw [state7]; exact image6
    have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by rw [state7, ← next_pc c.base 6 7 (by decide)]; exact read_put _ _ _
    have mem7 : t7.mem = s.mem := by rw [state7]; exact mem6
    have reg7_10 : t7.regs.get? .x10 = some c.state := by rw [state7]; exact (readFall c.base 6 t6 .x10 (by decide) (by decide)).trans reg6_10
    have reg7_11 : t7.regs.get? .x11 = some c.input := by rw [state7]; exact (readFall c.base 6 t6 .x11 (by decide) (by decide)).trans reg6_11
    have reg7_12 : t7.regs.get? .x12 = some c.output := by rw [state7]; exact (readFall c.base 6 t6 .x12 (by decide) (by decide)).trans reg6_12
    have reg7_13 : t7.regs.get? .x13 = some kind := by rw [state7]; exact (readFall c.base 6 t6 .x13 (by decide) (by decide)).trans reg6_13
    have reg7_14 : t7.regs.get? .x14 = some bytes := by rw [state7]; exact (readFall c.base 6 t6 .x14 (by decide) (by decide)).trans reg6_14
    have reg7_15 : t7.regs.get? .x15 = some room := by rw [state7]; exact (readFall c.base 6 t6 .x15 (by decide) (by decide)).trans reg6_15
    have reg7_16 : t7.regs.get? .x16 = some count := by rw [state7]; exact (readFall c.base 6 t6 .x16 (by decide) (by decide)).trans reg6_16
    obtain ⟨t8, state8⟩ : ∃ t, t = writeAdvanced c.base 7 t7 .x17 offset := ⟨_, rfl⟩
    have step7 : ClosedSingle c p 7 t7 t8 := by
      rw [state8]
      apply closedWrite b stable7 image7 7 pc7 .x17 offset (by decide)
      intro m regs
      apply ShellSize.RISCV64.execute_addi m _ (.Regidx 16) (.Regidx 17) 24 count (readR16 m _ (readPrepared regs (by decide) reg7_16))
      change (wX_bits (.Regidx 17) (count + 24#64)).run m = _; rw [← q.offset_word]; rfl
    have event7 : observe c.base (siteAt 7) t7 = expectedEvent c 7 := rfl
    have stable8 : Stable p s t8 := by rw [state8]; exact stable_write stable7 c.base 7 .x17 offset (by decide)
    have image8 : ImageMapped (p.view t8) c.base := by rw [state8]; exact imageAfterWrite 7 .x17 offset image7
    have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by rw [state8]; exact pc_after 7 8 t7 .x17 offset (by decide)
    have mem8 : t8.mem = s.mem := by rw [state8]; exact mem7
    have reg8_10 : t8.regs.get? .x10 = some c.state := by rw [state8]; exact (readAdvancedOther c.base 7 t7 .x17 .x10 offset (by decide) (by decide) (by decide)).trans reg7_10
    have reg8_11 : t8.regs.get? .x11 = some c.input := by rw [state8]; exact (readAdvancedOther c.base 7 t7 .x17 .x11 offset (by decide) (by decide) (by decide)).trans reg7_11
    have reg8_12 : t8.regs.get? .x12 = some c.output := by rw [state8]; exact (readAdvancedOther c.base 7 t7 .x17 .x12 offset (by decide) (by decide) (by decide)).trans reg7_12
    have reg8_13 : t8.regs.get? .x13 = some kind := by rw [state8]; exact (readAdvancedOther c.base 7 t7 .x17 .x13 offset (by decide) (by decide) (by decide)).trans reg7_13
    have reg8_14 : t8.regs.get? .x14 = some bytes := by rw [state8]; exact (readAdvancedOther c.base 7 t7 .x17 .x14 offset (by decide) (by decide) (by decide)).trans reg7_14
    have reg8_15 : t8.regs.get? .x15 = some room := by rw [state8]; exact (readAdvancedOther c.base 7 t7 .x17 .x15 offset (by decide) (by decide) (by decide)).trans reg7_15
    have reg8_16 : t8.regs.get? .x16 = some count := by rw [state8]; exact (readAdvancedOther c.base 7 t7 .x17 .x16 offset (by decide) (by decide) (by decide)).trans reg7_16
    have reg8_17 : t8.regs.get? .x17 = some offset := by rw [state8]; exact readAdvancedSame c.base 7 t7 .x17 offset (by decide)
    obtain ⟨t9, state9⟩ : ∃ t, t = writeAdvanced c.base 8 t8 .x5 record := ⟨_, rfl⟩
    have step8 : ClosedSingle c p 8 t8 t9 := by
      rw [state9]
      apply closedWrite b stable8 image8 8 pc8 .x5 record (by decide)
      intro m regs
      apply ShellSize.RISCV64.execute_add m (.Regidx 10) (.Regidx 17) (.Regidx 5) c.state offset _ (readR10 m _ (readPrepared regs (by decide) reg8_10)) (readR17 m _ (readPrepared regs (by decide) reg8_17))
      rfl
    have event8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := rfl
    have stable9 : Stable p s t9 := by rw [state9]; exact stable_write stable8 c.base 8 .x5 record (by decide)
    have image9 : ImageMapped (p.view t9) c.base := by rw [state9]; exact imageAfterWrite 8 .x5 record image8
    have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by rw [state9]; exact pc_after 8 9 t8 .x5 record (by decide)
    have mem9 : t9.mem = s.mem := by rw [state9]; exact mem8
    have reg9_10 : t9.regs.get? .x10 = some c.state := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x5 .x10 record (by decide) (by decide) (by decide)).trans reg8_10
    have reg9_11 : t9.regs.get? .x11 = some c.input := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x5 .x11 record (by decide) (by decide) (by decide)).trans reg8_11
    have reg9_12 : t9.regs.get? .x12 = some c.output := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x5 .x12 record (by decide) (by decide) (by decide)).trans reg8_12
    have reg9_13 : t9.regs.get? .x13 = some kind := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x5 .x13 record (by decide) (by decide) (by decide)).trans reg8_13
    have reg9_14 : t9.regs.get? .x14 = some bytes := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x5 .x14 record (by decide) (by decide) (by decide)).trans reg8_14
    have reg9_15 : t9.regs.get? .x15 = some room := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x5 .x15 record (by decide) (by decide) (by decide)).trans reg8_15
    have reg9_16 : t9.regs.get? .x16 = some count := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x5 .x16 record (by decide) (by decide) (by decide)).trans reg8_16
    have reg9_17 : t9.regs.get? .x17 = some offset := by rw [state9]; exact (readAdvancedOther c.base 8 t8 .x5 .x17 record (by decide) (by decide) (by decide)).trans reg8_17
    have reg9_5 : t9.regs.get? .x5 = some record := by rw [state9]; exact readAdvancedSame c.base 8 t8 .x5 record (by decide)
    obtain ⟨t10, state10⟩ : ∃ t, t = writeAdvanced c.base 9 t9 .x16 updated := ⟨_, rfl⟩
    have step9 : ClosedSingle c p 9 t9 t10 := by
      rw [state10]
      apply closedWrite b stable9 image9 9 pc9 .x16 updated (by decide)
      intro m regs
      apply ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 14) (.Regidx 16) count bytes _ (readR16 m _ (readPrepared regs (by decide) reg9_16)) (readR14 m _ (readPrepared regs (by decide) reg9_14))
      rw [← q.count_word]; rfl
    have event9 : observe c.base (siteAt 9) t9 = expectedEvent c 9 := rfl
    have stable10 : Stable p s t10 := by rw [state10]; exact stable_write stable9 c.base 9 .x16 updated (by decide)
    have image10 : ImageMapped (p.view t10) c.base := by rw [state10]; exact imageAfterWrite 9 .x16 updated image9
    have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by rw [state10]; exact pc_after 9 10 t9 .x16 updated (by decide)
    have mem10 : t10.mem = s.mem := by rw [state10]; exact mem9
    have reg10_10 : t10.regs.get? .x10 = some c.state := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x16 .x10 updated (by decide) (by decide) (by decide)).trans reg9_10
    have reg10_11 : t10.regs.get? .x11 = some c.input := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x16 .x11 updated (by decide) (by decide) (by decide)).trans reg9_11
    have reg10_12 : t10.regs.get? .x12 = some c.output := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x16 .x12 updated (by decide) (by decide) (by decide)).trans reg9_12
    have reg10_13 : t10.regs.get? .x13 = some kind := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x16 .x13 updated (by decide) (by decide) (by decide)).trans reg9_13
    have reg10_14 : t10.regs.get? .x14 = some bytes := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x16 .x14 updated (by decide) (by decide) (by decide)).trans reg9_14
    have reg10_15 : t10.regs.get? .x15 = some room := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x16 .x15 updated (by decide) (by decide) (by decide)).trans reg9_15
    have reg10_16 : t10.regs.get? .x16 = some updated := by rw [state10]; exact readAdvancedSame c.base 9 t9 .x16 updated (by decide)
    have reg10_17 : t10.regs.get? .x17 = some offset := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x16 .x17 updated (by decide) (by decide) (by decide)).trans reg9_17
    have reg10_5 : t10.regs.get? .x5 = some record := by rw [state10]; exact (readAdvancedOther c.base 9 t9 .x16 .x5 updated (by decide) (by decide) (by decide)).trans reg9_5
    obtain ⟨t11, state11⟩ : ∃ t, t = storedOutput c.base (p.physical (c.atState 16)) updated 10 t10 := ⟨_, rfl⟩
    have step10 : ClosedSingle c p 10 t10 t11 := by
      rw [state11]
      apply closedStore b stable10 image10 10 pc10 (.Regidx 16) (.Regidx 10) 16 rfl c.state (c.atState 16) rfl fits .count updated
      · intro m regs; exact (readR10 m _ (readPrepared regs (by decide) reg10_10))
      · intro m regs; exact (readR16 m _ (readPrepared regs (by decide) reg10_16))
    have event10 : observe c.base (siteAt 10) t10 = expectedEvent c 10 := by
      change Observation.mk _ _ ((t10.regs.get? .x10).map fun ptr => (true, ptr + 16#64, 8)) = _
      rw [reg10_10]
      rfl
    have stable11 : Stable p s t11 := by
      rw [state11]
      exact (stable_patch_word b (stable10.put .nextPC _ rfl) (c.atState 16) updated fits .count).put .PC _ rfl
    have image11 : ImageMapped (p.view t11) c.base := by
      rw [state11]; exact image_patched_word b image10 (c.atState 16) updated fits .count
    have pc11 : t11.regs.get? .PC = some (sitePC c.base 11) := by
      rw [state11, ← next_pc c.base 10 11 (by decide)]; exact read_put _ _ _
    have mem11 : t11.mem = (patchWord s (p.physical (c.atState 16)) updated).mem := by
      rw [state11, storedOutputMemory]; exact patchWord_mem_congr _ _ _ _ mem10
    have reg11_10 : t11.regs.get? .x10 = some c.state := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x10 (by decide) (by decide)).trans reg10_10
    have reg11_11 : t11.regs.get? .x11 = some c.input := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x11 (by decide) (by decide)).trans reg10_11
    have reg11_12 : t11.regs.get? .x12 = some c.output := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x12 (by decide) (by decide)).trans reg10_12
    have reg11_13 : t11.regs.get? .x13 = some kind := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x13 (by decide) (by decide)).trans reg10_13
    have reg11_14 : t11.regs.get? .x14 = some bytes := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x14 (by decide) (by decide)).trans reg10_14
    have reg11_15 : t11.regs.get? .x15 = some room := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x15 (by decide) (by decide)).trans reg10_15
    have reg11_16 : t11.regs.get? .x16 = some updated := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x16 (by decide) (by decide)).trans reg10_16
    have reg11_17 : t11.regs.get? .x17 = some offset := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x17 (by decide) (by decide)).trans reg10_17
    have reg11_5 : t11.regs.get? .x5 = some record := by rw [state11]; exact (readStoredOutput c.base _ _ 10 t10 .x5 (by decide) (by decide)).trans reg10_5
    obtain ⟨t12, state12⟩ : ∃ t, t = writeAdvanced c.base 11 t11 .x6 endOfRecord := ⟨_, rfl⟩
    have step11 : ClosedSingle c p 11 t11 t12 := by
      rw [state12]
      apply closedWrite b stable11 image11 11 pc11 .x6 endOfRecord (by decide)
      intro m regs
      apply ShellSize.RISCV64.execute_add m (.Regidx 5) (.Regidx 14) (.Regidx 6) record bytes _ (readR5 m _ (readPrepared regs (by decide) reg11_5)) (readR14 m _ (readPrepared regs (by decide) reg11_14))
      rfl
    have event11 : observe c.base (siteAt 11) t11 = expectedEvent c 11 := rfl
    have stable12 : Stable p s t12 := by rw [state12]; exact stable_write stable11 c.base 11 .x6 endOfRecord (by decide)
    have image12 : ImageMapped (p.view t12) c.base := by rw [state12]; exact imageAfterWrite 11 .x6 endOfRecord image11
    have pc12 : t12.regs.get? .PC = some (sitePC c.base 12) := by rw [state12]; exact pc_after 11 12 t11 .x6 endOfRecord (by decide)
    have mem12 : t12.mem = (patchWord s (p.physical (c.atState 16)) updated).mem := by rw [state12]; exact mem11
    have reg12_10 : t12.regs.get? .x10 = some c.state := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x10 endOfRecord (by decide) (by decide) (by decide)).trans reg11_10
    have reg12_11 : t12.regs.get? .x11 = some c.input := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x11 endOfRecord (by decide) (by decide) (by decide)).trans reg11_11
    have reg12_12 : t12.regs.get? .x12 = some c.output := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x12 endOfRecord (by decide) (by decide) (by decide)).trans reg11_12
    have reg12_13 : t12.regs.get? .x13 = some kind := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x13 endOfRecord (by decide) (by decide) (by decide)).trans reg11_13
    have reg12_14 : t12.regs.get? .x14 = some bytes := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x14 endOfRecord (by decide) (by decide) (by decide)).trans reg11_14
    have reg12_15 : t12.regs.get? .x15 = some room := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x15 endOfRecord (by decide) (by decide) (by decide)).trans reg11_15
    have reg12_16 : t12.regs.get? .x16 = some updated := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x16 endOfRecord (by decide) (by decide) (by decide)).trans reg11_16
    have reg12_17 : t12.regs.get? .x17 = some offset := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x17 endOfRecord (by decide) (by decide) (by decide)).trans reg11_17
    have reg12_5 : t12.regs.get? .x5 = some record := by rw [state12]; exact (readAdvancedOther c.base 11 t11 .x6 .x5 endOfRecord (by decide) (by decide) (by decide)).trans reg11_5
    have reg12_6 : t12.regs.get? .x6 = some endOfRecord := by rw [state12]; exact readAdvancedSame c.base 11 t11 .x6 endOfRecord (by decide)
    obtain ⟨t13, state13⟩ : ∃ t, t = storedOutput c.base (p.physical (c.atState q.last)) 0 12 t12 := ⟨_, rfl⟩
    have step12 : ClosedSingle c p 12 t12 t13 := by
      rw [state13]
      apply closedStore b stable12 image12 12 pc12 (.Regidx 0) (.Regidx 6) (-8) rfl endOfRecord (c.atState q.last) (by change endOfRecord + (-8#64) = _; rw [← BitVec.sub_eq_add_neg]; exact endAddress c b.layout) fits .last 0
      · intro m regs; exact (readR6 m _ (readPrepared regs (by decide) reg12_6))
      · intro m _; rfl
    have event12 : observe c.base (siteAt 12) t12 = expectedEvent c 12 := by
      change Observation.mk _ _ ((t12.regs.get? .x6).map fun ptr => (true, ptr - 8#64, 8)) = _
      rw [reg12_6]
      change Observation.mk _ _ (some (true, endOfRecord - 8#64, 8)) = _
      rw [show endOfRecord - 8#64 = c.atState q.last from endAddress c b.layout]; rfl
    have stable13 : Stable p s t13 := by
      rw [state13]
      exact (stable_patch_word b (stable12.put .nextPC _ rfl) (c.atState q.last) 0 fits .last).put .PC _ rfl
    have image13 : ImageMapped (p.view t13) c.base := by
      rw [state13]; exact image_patched_word b image12 (c.atState q.last) 0 fits .last
    have pc13 : t13.regs.get? .PC = some (sitePC c.base 13) := by
      rw [state13, ← next_pc c.base 12 13 (by decide)]; exact read_put _ _ _
    have mem13 : t13.mem = (patchWord (patchWord s (p.physical (c.atState 16)) updated) (p.physical (c.atState q.last)) 0).mem := by
      rw [state13, storedOutputMemory]; exact patchWord_mem_congr _ _ _ _ mem12
    have reg13_10 : t13.regs.get? .x10 = some c.state := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x10 (by decide) (by decide)).trans reg12_10
    have reg13_11 : t13.regs.get? .x11 = some c.input := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x11 (by decide) (by decide)).trans reg12_11
    have reg13_12 : t13.regs.get? .x12 = some c.output := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x12 (by decide) (by decide)).trans reg12_12
    have reg13_13 : t13.regs.get? .x13 = some kind := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x13 (by decide) (by decide)).trans reg12_13
    have reg13_14 : t13.regs.get? .x14 = some bytes := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x14 (by decide) (by decide)).trans reg12_14
    have reg13_15 : t13.regs.get? .x15 = some room := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x15 (by decide) (by decide)).trans reg12_15
    have reg13_16 : t13.regs.get? .x16 = some updated := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x16 (by decide) (by decide)).trans reg12_16
    have reg13_17 : t13.regs.get? .x17 = some offset := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x17 (by decide) (by decide)).trans reg12_17
    have reg13_5 : t13.regs.get? .x5 = some record := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x5 (by decide) (by decide)).trans reg12_5
    have reg13_6 : t13.regs.get? .x6 = some endOfRecord := by rw [state13]; exact (readStoredOutput c.base _ _ 12 t12 .x6 (by decide) (by decide)).trans reg12_6
    obtain ⟨t14, state14⟩ : ∃ t, t = storedOutput c.base (p.physical record) bytes 13 t13 := ⟨_, rfl⟩
    have step13 : ClosedSingle c p 13 t13 t14 := by
      rw [state14]
      apply closedStore b stable13 image13 13 pc13 (.Regidx 14) (.Regidx 5) 0 rfl record record (BitVec.add_zero _) fits .size bytes
      · intro m regs; exact (readR5 m _ (readPrepared regs (by decide) reg13_5))
      · intro m regs; exact (readR14 m _ (readPrepared regs (by decide) reg13_14))
    have event13 : observe c.base (siteAt 13) t13 = expectedEvent c 13 := by
      change Observation.mk _ _ ((t13.regs.get? .x5).map fun ptr => (true, ptr, 8)) = _
      rw [reg13_5]
      rfl
    have stable14 : Stable p s t14 := by
      rw [state14]
      exact (stable_patch_word b (stable13.put .nextPC _ rfl) record bytes fits .size).put .PC _ rfl
    have image14 : ImageMapped (p.view t14) c.base := by
      rw [state14]; exact image_patched_word b image13 record bytes fits .size
    have pc14 : t14.regs.get? .PC = some (sitePC c.base 14) := by
      rw [state14, ← next_pc c.base 13 14 (by decide)]; exact read_put _ _ _
    have mem14 : t14.mem = (patchWord (patchWord (patchWord s (p.physical (c.atState 16)) updated) (p.physical (c.atState q.last)) 0) (p.physical record) bytes).mem := by
      rw [state14, storedOutputMemory]; exact patchWord_mem_congr _ _ _ _ mem13
    have reg14_10 : t14.regs.get? .x10 = some c.state := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x10 (by decide) (by decide)).trans reg13_10
    have reg14_11 : t14.regs.get? .x11 = some c.input := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x11 (by decide) (by decide)).trans reg13_11
    have reg14_12 : t14.regs.get? .x12 = some c.output := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x12 (by decide) (by decide)).trans reg13_12
    have reg14_13 : t14.regs.get? .x13 = some kind := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x13 (by decide) (by decide)).trans reg13_13
    have reg14_14 : t14.regs.get? .x14 = some bytes := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x14 (by decide) (by decide)).trans reg13_14
    have reg14_15 : t14.regs.get? .x15 = some room := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x15 (by decide) (by decide)).trans reg13_15
    have reg14_16 : t14.regs.get? .x16 = some updated := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x16 (by decide) (by decide)).trans reg13_16
    have reg14_17 : t14.regs.get? .x17 = some offset := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x17 (by decide) (by decide)).trans reg13_17
    have reg14_5 : t14.regs.get? .x5 = some record := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x5 (by decide) (by decide)).trans reg13_5
    have reg14_6 : t14.regs.get? .x6 = some endOfRecord := by rw [state14]; exact (readStoredOutput c.base _ _ 13 t13 .x6 (by decide) (by decide)).trans reg13_6
    obtain ⟨t15, state15⟩ : ∃ t, t = storedOutput c.base (p.physical (c.atState (q.offset + 8))) kind 14 t14 := ⟨_, rfl⟩
    have step14 : ClosedSingle c p 14 t14 t15 := by
      rw [state15]
      apply closedStore b stable14 image14 14 pc14 (.Regidx 13) (.Regidx 5) 8 rfl record (c.atState (q.offset + 8)) (taggedAddress c) fits .kind kind
      · intro m regs; exact (readR5 m _ (readPrepared regs (by decide) reg14_5))
      · intro m regs; exact (readR13 m _ (readPrepared regs (by decide) reg14_13))
    have event14 : observe c.base (siteAt 14) t14 = expectedEvent c 14 := by
      change Observation.mk _ _ ((t14.regs.get? .x5).map fun ptr => (true, ptr + 8#64, 8)) = _
      rw [reg14_5]
      change Observation.mk _ _ (some (true, record + 8#64, 8)) = _
      rw [show record + 8#64 = c.atState (q.offset + 8) from taggedAddress c]; rfl
    have stable15 : Stable p s t15 := by
      rw [state15]
      exact (stable_patch_word b (stable14.put .nextPC _ rfl) (c.atState (q.offset + 8)) kind fits .kind).put .PC _ rfl
    have image15 : ImageMapped (p.view t15) c.base := by
      rw [state15]; exact image_patched_word b image14 (c.atState (q.offset + 8)) kind fits .kind
    have pc15 : t15.regs.get? .PC = some (sitePC c.base 15) := by
      rw [state15, ← next_pc c.base 14 15 (by decide)]; exact read_put _ _ _
    have mem15 : t15.mem = (patchWord (patchWord (patchWord (patchWord s (p.physical (c.atState 16)) updated) (p.physical (c.atState q.last)) 0) (p.physical record) bytes) (p.physical (c.atState (q.offset + 8))) kind).mem := by
      rw [state15, storedOutputMemory]; exact patchWord_mem_congr _ _ _ _ mem14
    have reg15_10 : t15.regs.get? .x10 = some c.state := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x10 (by decide) (by decide)).trans reg14_10
    have reg15_11 : t15.regs.get? .x11 = some c.input := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x11 (by decide) (by decide)).trans reg14_11
    have reg15_12 : t15.regs.get? .x12 = some c.output := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x12 (by decide) (by decide)).trans reg14_12
    have reg15_13 : t15.regs.get? .x13 = some kind := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x13 (by decide) (by decide)).trans reg14_13
    have reg15_14 : t15.regs.get? .x14 = some bytes := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x14 (by decide) (by decide)).trans reg14_14
    have reg15_15 : t15.regs.get? .x15 = some room := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x15 (by decide) (by decide)).trans reg14_15
    have reg15_16 : t15.regs.get? .x16 = some updated := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x16 (by decide) (by decide)).trans reg14_16
    have reg15_17 : t15.regs.get? .x17 = some offset := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x17 (by decide) (by decide)).trans reg14_17
    have reg15_5 : t15.regs.get? .x5 = some record := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x5 (by decide) (by decide)).trans reg14_5
    have reg15_6 : t15.regs.get? .x6 = some endOfRecord := by rw [state15]; exact (readStoredOutput c.base _ _ 14 t14 .x6 (by decide) (by decide)).trans reg14_6
    obtain ⟨t16, state16⟩ : ∃ t, t = storedOutput c.base (p.physical c.output) offset 15 t15 := ⟨_, rfl⟩
    have step15 : ClosedSingle c p 15 t15 t16 := by
      rw [state16]
      apply closedStore b stable15 image15 15 pc15 (.Regidx 17) (.Regidx 12) 0 rfl c.output c.output (BitVec.add_zero _) fits .output offset
      · intro m regs; exact (readR12 m _ (readPrepared regs (by decide) reg15_12))
      · intro m regs; exact (readR17 m _ (readPrepared regs (by decide) reg15_17))
    have event15 : observe c.base (siteAt 15) t15 = expectedEvent c 15 := by
      change Observation.mk _ _ ((t15.regs.get? .x12).map fun ptr => (true, ptr, 8)) = _
      rw [reg15_12]
      rfl
    have stable16 : Stable p s t16 := by
      rw [state16]
      exact (stable_patch_word b (stable15.put .nextPC _ rfl) c.output offset fits .output).put .PC _ rfl
    have image16 : ImageMapped (p.view t16) c.base := by
      rw [state16]; exact image_patched_word b image15 c.output offset fits .output
    have pc16 : t16.regs.get? .PC = some (sitePC c.base 16) := by
      rw [state16, ← next_pc c.base 15 16 (by decide)]; exact read_put _ _ _
    have mem16 : t16.mem = (patchWord (patchWord (patchWord (patchWord (patchWord s (p.physical (c.atState 16)) updated) (p.physical (c.atState q.last)) 0) (p.physical record) bytes) (p.physical (c.atState (q.offset + 8))) kind) (p.physical c.output) offset).mem := by
      rw [state16, storedOutputMemory]; exact patchWord_mem_congr _ _ _ _ mem15
    have reg16_10 : t16.regs.get? .x10 = some c.state := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x10 (by decide) (by decide)).trans reg15_10
    have reg16_11 : t16.regs.get? .x11 = some c.input := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x11 (by decide) (by decide)).trans reg15_11
    have reg16_12 : t16.regs.get? .x12 = some c.output := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x12 (by decide) (by decide)).trans reg15_12
    have reg16_13 : t16.regs.get? .x13 = some kind := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x13 (by decide) (by decide)).trans reg15_13
    have reg16_14 : t16.regs.get? .x14 = some bytes := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x14 (by decide) (by decide)).trans reg15_14
    have reg16_15 : t16.regs.get? .x15 = some room := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x15 (by decide) (by decide)).trans reg15_15
    have reg16_16 : t16.regs.get? .x16 = some updated := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x16 (by decide) (by decide)).trans reg15_16
    have reg16_17 : t16.regs.get? .x17 = some offset := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x17 (by decide) (by decide)).trans reg15_17
    have reg16_5 : t16.regs.get? .x5 = some record := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x5 (by decide) (by decide)).trans reg15_5
    have reg16_6 : t16.regs.get? .x6 = some endOfRecord := by rw [state16]; exact (readStoredOutput c.base _ _ 15 t15 .x6 (by decide) (by decide)).trans reg15_6
    obtain ⟨t17, state17⟩ : ∃ t, t = writeAdvanced c.base 16 t16 .x10 0 := ⟨_, rfl⟩
    have step16 : ClosedSingle c p 16 t16 t17 := by
      rw [state17]
      apply closedWrite b stable16 image16 16 pc16 .x10 0 (by decide)
      intro m _; exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 0 0 rfl rfl
    have stable17 : Stable p s t17 := by rw [state17]; exact stable_write stable16 c.base 16 .x10 0 (by decide)
    have image17 : ImageMapped (p.view t17) c.base := by rw [state17]; exact imageAfterWrite 16 .x10 0 image16
    have pc17 : t17.regs.get? .PC = some (sitePC c.base 17) := by rw [state17]; exact pc_after 16 17 t16 .x10 0 (by decide)
    let final := jumpAdvanced c.base 17 t17 c.stop
    have returnStep : ClosedSingle c p 17 t17 final := by
      apply closedJump b stable17 image17 17 pc17 c.stop
      intro m stablePrepared regs
      have linkM := (stablePrepared.1.registers .x1 rfl).trans link
      have next : m.regs.get? .nextPC = some (sequentialTarget c.base 17) := by rw [regs]; exact read_put _ _ _
      exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 17)
        linkM next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2⟩
    refine ⟨final, ?_, stable_branch stable17 c.base 17 c.stop, ?_, ?_⟩
    · have event16 : observe c.base (siteAt 16) t16 = expectedEvent c 16 := rfl
      have event17 : observe c.base (siteAt 17) t17 = expectedEvent c 17 := rfl
      simp only [path, if_pos fits]
      have serial := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons (step12.cons (step13.cons (step14.cons (step15.cons (step16.cons (returnStep.cons (.done final (read_put _ _ _)))))))))))))))))))
      simpa only [event0, event1, event2, event3, event4, event5, event6, event7, event8, event9, event10, event11, event12, event13, event14, event15, event16, event17] using serial
    · simp only [status, if_pos fits]; rw [show final = jumpAdvanced c.base 17 t17 c.stop from rfl, readJumped c.base 17 t17 c.stop .x10 (by decide) (by decide), state17]
      exact readAdvancedSame c.base 16 t16 .x10 0 (by decide)
    · change t17.mem = _; rw [state17]; simp only [resultState, reference, if_pos fits]; exact mem16
  ·
    have below : room.toNat < bytes.toNat := by rw [openRoom]; exact Nat.lt_of_not_ge fits
    obtain ⟨t18, state18⟩ : ∃ t, t = jumpAdvanced c.base 6 t6 (sitePC c.base 18) := ⟨_, rfl⟩
    have step6 : ClosedSingle c p 6 t6 t18 := by
      rw [state18]; apply closedJump b stable6 image6 6 pc6 (sitePC c.base 18)
      intro m st regs; simpa only [if_pos below] using branch6 m st regs
    have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := rfl
    have stable18 : Stable p s t18 := by rw [state18]; exact stable_branch stable6 c.base 6 (sitePC c.base 18)
    have image18 : ImageMapped (p.view t18) c.base := by rw [state18]; exact image6
    have pc18 : t18.regs.get? .PC = some (sitePC c.base 18) := by rw [state18]; exact read_put _ _ _
    have mem18 : t18.mem = s.mem := by rw [state18]; exact mem6
    obtain ⟨t19, state19⟩ : ∃ t, t = writeAdvanced c.base 18 t18 .x10 1 := ⟨_, rfl⟩
    have step18 : ClosedSingle c p 18 t18 t19 := by
      rw [state19]
      apply closedWrite b stable18 image18 18 pc18 .x10 1 (by decide)
      intro m _; exact ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 10) 1 0 rfl rfl
    have stable19 : Stable p s t19 := by rw [state19]; exact stable_write stable18 c.base 18 .x10 1 (by decide)
    have image19 : ImageMapped (p.view t19) c.base := by rw [state19]; exact imageAfterWrite 18 .x10 1 image18
    have pc19 : t19.regs.get? .PC = some (sitePC c.base 19) := by rw [state19]; exact pc_after 18 19 t18 .x10 1 (by decide)
    let final := jumpAdvanced c.base 19 t19 c.stop
    have returnStep : ClosedSingle c p 19 t19 final := by
      apply closedJump b stable19 image19 19 pc19 c.stop
      intro m stablePrepared regs
      have linkM := (stablePrepared.1.registers .x1 rfl).trans link
      have next : m.regs.get? .nextPC = some (sequentialTarget c.base 19) := by rw [regs]; exact read_put _ _ _
      exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 19)
        linkM next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2⟩
    refine ⟨final, ?_, stable_branch stable19 c.base 19 c.stop, ?_, ?_⟩
    · have event18 : observe c.base (siteAt 18) t18 = expectedEvent c 18 := rfl
      have event19 : observe c.base (siteAt 19) t19 = expectedEvent c 19 := rfl
      simp only [path, if_neg fits]
      have serial := step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step18.cons (returnStep.cons (.done final (read_put _ _ _))))))))))
      simpa only [event0, event1, event2, event3, event4, event5, event6, event18, event19] using serial
    · simp only [status, if_neg fits]; rw [show final = jumpAdvanced c.base 19 t19 c.stop from rfl, readJumped c.base 19 t19 c.stop .x10 (by decide) (by decide), state19]
      exact readAdvancedSame c.base 18 t18 .x10 1 (by decide)
    · change t19.mem = _; rw [state19]; simp only [resultState, reference, if_neg fits]; exact mem18

end Libp2p.QEvent.RISCV64
