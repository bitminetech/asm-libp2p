import Proofs.QConnOfRISCV64Support

namespace Libp2p.QConnOf.RISCV64
set_option maxRecDepth 7000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchWord patchWord_mem_congr aligned_offset)

private theorem pc_after {base : Address} (i j : Fin 27) (t : Machine)
    (r : Register) (v : RegisterType r)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    (writeAdvanced base i t r v).regs.get? .PC = some (sitePC base j) := by
  rw [← next_pc base i j adjacent]
  exact read_put _ _ _

private theorem lastTwo {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 25)) (link : s.regs.get? .x1 = some c.stop) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) t [expectedEvent c 25, expectedEvent c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = t.mem := by
  let zeroed := writeAdvanced c.base 25 t .x10 0#64
  have zeroStep : ClosedSingle c p 25 t zeroed := by
    apply closedWrite b stable loaded 25 pc .x10 0 (by decide)
    intro m _
    exact VarintLength.RISCV64.execute_zero m
  have stableZero := stable_write stable c.base 25 .x10 0 (by decide)
  have imageZero : ImageMapped (p.view zeroed) c.base := imageAfterWrite 25 .x10 0 loaded
  have pc20 : zeroed.regs.get? .PC = some (sitePC c.base 26) := pc_after 25 26 t .x10 0 (by decide)
  let final := jumpAdvanced c.base 26 zeroed c.stop
  have returnStep : ClosedSingle c p 26 zeroed final := by
    apply closedJump b stableZero imageZero 26 pc20 c.stop
    intro m stablePrepared regs
    have linkM := (stablePrepared.1.registers .x1 rfl).trans link
    have next : m.regs.get? .nextPC = some (sequentialTarget c.base 26) := by
      rw [regs]
      exact read_put _ _ _
    exact VarintLength.RISCV64.execute_return m c.stop (sequentialTarget c.base 26)
      linkM next b.returnEven ⟨(b.profile m stablePrepared).1, (b.profile m stablePrepared).2.1⟩
  refine ⟨final, zeroStep.cons (returnStep.cons (.done final (read_put _ _ _))),
    stable_branch stableZero c.base 26 c.stop, ?_, rfl⟩
  rw [show final = jumpAdvanced c.base 26 zeroed c.stop from rfl, readJumped _ _ _ _ _ (by decide) (by decide)]
  exact readAdvancedSame _ _ _ _ _ (by decide)

private theorem storedOutputMemory (base physical value : Address) (i : Fin 27) (t : Machine) :
    (storedOutput base physical value i t).mem = (patchWord t physical value).mem :=
  patchWord_mem_congr _ _ _ _ rfl

private theorem readFall (base : Address) (i : Fin 27) (t : Machine)
    (r : Register) (pc : .PC ≠ r) (next : .nextPC ≠ r) :
    (fallthrough base i t).regs.get? r = t.regs.get? r := by
  simp only [fallthrough, prepared, read_put_other _ _ _ _ (Ne.symm pc),
    read_put_other _ _ _ _ (Ne.symm next)]

private theorem finish {c : Call} {p : Placement} {s t : Machine}
    (b : Boundary c p s) (stable : Stable p s t) (loaded : ImageMapped (p.view t) c.base)
    (pc : t.regs.get? .PC = some (sitePC c.base 24)) (link : s.regs.get? .x1 = some c.stop)
    (mem : t.mem = s.mem) (value : t.regs.get? .x16 = some (BitVec.ofNat 64 c.lookup.result)) :
    ∃ final, ClosedExecution c.base c.stop (PeerSafe c p) t
      [expectedEvent c 24, expectedEvent c 25, expectedEvent c 26] final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧ final.mem = (resultState c p s).mem := by
  let result := BitVec.ofNat 64 c.lookup.result
  let written := storedOutput c.base (p.physical c.output) result 24 t
  have dest := (stable.1.registers .x12 rfl).trans b.initialOutput
  have outputStep : ClosedSingle c p 24 t written := by
    apply closedOutput b stable loaded 24 pc (.Regidx 16) (.Regidx 12) 0 rfl c.output
      (BitVec.add_zero _) result
    · intro m regs
      have atR : m.regs.get? .x12 = some c.output := by
        rw [regs, prepared, read_put_other _ _ _ _ (by decide : Register.x12 ≠ .nextPC)]
        exact dest
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x12 _ atR]
    · intro m regs
      have atR : m.regs.get? .x16 = some result := by
        rw [regs, prepared, read_put_other _ _ _ _ (by decide : Register.x16 ≠ .nextPC)]
        exact value
      simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x16 _ atR]
  have event : observe c.base (siteAt 24) t = expectedEvent c 24 := by
    change Observation.mk _ _ ((t.regs.get? .x12).map fun ptr => (true, ptr, 8)) = _
    rw [dest]
    rfl
  have stableOut : Stable p s written := (stable_patch_output b (stable.put .nextPC _ rfl) result).put .PC _ rfl
  have imageOut : ImageMapped (p.view written) c.base := image_patched_output b loaded result
  have pc25 : written.regs.get? .PC = some (sitePC c.base 25) := by
    rw [← next_pc c.base 24 25 (by decide)]
    exact read_put _ _ _
  obtain ⟨final, rest, fs, status, memory⟩ := lastTwo b stableOut imageOut pc25 link
  refine ⟨final, ?_, fs, status, ?_⟩
  · rw [← event]
    exact outputStep.cons rest
  · rw [memory, show written = storedOutput c.base (p.physical c.output) result 24 t from rfl, storedOutputMemory]
    exact patchWord_mem_congr _ _ _ _ mem

private theorem readR5 (m : Machine) (value : Address) (known : m.regs.get? .x5 = some value) :
    (rX_bits (.Regidx 5)).run m = .ok value m := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read m .x5 _ known] <;>
    exact run_read m .x5 _ known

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

private theorem readPrepared {base : Address} {m t : Machine} {i : Fin 27} {r : Register}
    {value : RegisterType r} (regs : m.regs = (prepared base i t).regs)
    (different : r ≠ .nextPC) (previous : t.regs.get? r = some value) :
    m.regs.get? r = some value := by
  rw [regs, prepared, read_put_other _ _ _ _ different]
  exact previous

theorem closed_refinement {c : Call} {p : Placement} {s : Machine}
    (b : Boundary c p s) (loaded : ImageMapped (p.view s) c.base)
    (pc0 : s.regs.get? .PC = some (sitePC c.base 0)) (link : s.regs.get? .x1 = some c.stop) :
    ∃ f, ClosedExecution c.base c.stop (PeerSafe c p) s ((path c).map (expectedEvent c)) f ∧
      Stable p s f ∧ f.regs.get? .x10 = some 0#64 ∧ f.mem = (resultState c p s).mem := by
  let handle := c.lookup.handle
  let shifted := handle <<< (32 : Nat)
  let key := BitVec.ofNat 64 c.lookup.key
  let count := BitVec.ofNat 64 c.lookup.geometry.count
  let map := BitVec.ofNat 64 c.lookup.map
  let mapBase := c.state + map
  let disp := key <<< (2 : Nat)
  let index := c.lookup.entry c.lookup.key
  let row := index.setWidth 64
  let start := BitVec.ofNat 64 c.lookup.geometry.start
  let product := row * 1680#64
  let offset := BitVec.ofNat 64 c.lookup.offset
  let phase := c.lookup.phase c.lookup.index
  let flags := c.lookup.flags c.lookup.index
  let masked := flags &&& 1024#64
  let bound := c.lookup.boundHandle c.lookup.index
  have keyShift : shifted >>> (32 : Nat) = key := (narrowByShift handle).trans c.lookup.keyWord
  have mapSum : mapBase + disp = c.mapAddress := c.lookup.shiftedMapAddress c.state
  have offsetWord : start + product = offset := c.lookup.offsetWord
  let t0 := s
  have stable0 := Stable.refl p s
  have image0 := loaded
  have mem0 : t0.mem = s.mem := rfl
  have reg0_10 := b.initialState
  have reg0_11 := b.initialInput

  obtain ⟨t1, state1⟩ : ∃ t, t = writeAdvanced c.base 0 t0 .x11 handle := ⟨_, rfl⟩
  have step0 : ClosedSingle c p 0 t0 t1 := by
    rw [state1]
    have data : word p t0 c.input = handle := by
      unfold word
      rw [MemStable.view (p := p) mem0]
      exact b.handleWord
    apply closedLoad b stable0 image0 0 pc0
      0 (.Regidx 11) (.Regidx 11) .x11 (by decide) rfl c.input c.input (BitVec.add_zero _)
      (.input) handle data handle
    · intro m regs
      exact (readR11 m _ (readPrepared regs (by decide) reg0_11))
    · intro m
      rfl
  have event0 : observe c.base (siteAt 0) t0 = expectedEvent c 0 := by
    change Observation.mk _ _ ((t0.regs.get? .x11).map fun ptr => (false, ptr, 8)) = _
    rw [reg0_11]
    rfl
  have stable1 : Stable p s t1 := by rw [state1]; exact stable_write stable0 c.base 0 .x11 handle (by decide)
  have mem1 : t1.mem = s.mem := by rw [state1]; exact mem0
  have image1 : ImageMapped (p.view t1) c.base := MemStable.image (p := p) mem1 loaded
  have pc1 : t1.regs.get? .PC = some (sitePC c.base 1) := by rw [state1]; exact pc_after 0 1 t0 .x11 handle (by decide)
  have reg1_10 := (show t1.regs.get? .x10 = t0.regs.get? .x10 from by rw [state1]; exact readAdvancedOther c.base 0 t0 .x11 .x10 handle (by decide) (by decide) (by decide)).trans reg0_10
  have reg1_11 : t1.regs.get? .x11 = some handle := by rw [state1]; exact readAdvancedSame c.base 0 t0 .x11 handle (by decide)
  obtain ⟨t2, state2⟩ : ∃ t, t = writeAdvanced c.base 1 t1 .x13 shifted := ⟨_, rfl⟩
  have step1 : ClosedSingle c p 1 t1 t2 := by
    rw [state2]
    apply closedWrite b stable1 image1 1 pc1 .x13 shifted (by decide)
    intro m regs
    apply shift_left m (.Regidx 11) (.Regidx 13) 32 handle (readR11 m _ (readPrepared regs (by decide) reg1_11)) _
    · rfl
  have event1 : observe c.base (siteAt 1) t1 = expectedEvent c 1 := rfl
  have stable2 : Stable p s t2 := by rw [state2]; exact stable_write stable1 c.base 1 .x13 shifted (by decide)
  have mem2 : t2.mem = s.mem := by rw [state2]; exact mem1
  have image2 : ImageMapped (p.view t2) c.base := MemStable.image (p := p) mem2 loaded
  have pc2 : t2.regs.get? .PC = some (sitePC c.base 2) := by rw [state2]; exact pc_after 1 2 t1 .x13 shifted (by decide)
  have reg2_10 := (show t2.regs.get? .x10 = t1.regs.get? .x10 from by rw [state2]; exact readAdvancedOther c.base 1 t1 .x13 .x10 shifted (by decide) (by decide) (by decide)).trans reg1_10
  have reg2_11 := (show t2.regs.get? .x11 = t1.regs.get? .x11 from by rw [state2]; exact readAdvancedOther c.base 1 t1 .x13 .x11 shifted (by decide) (by decide) (by decide)).trans reg1_11
  have reg2_13 : t2.regs.get? .x13 = some shifted := by rw [state2]; exact readAdvancedSame c.base 1 t1 .x13 shifted (by decide)
  obtain ⟨t3, state3⟩ : ∃ t, t = writeAdvanced c.base 2 t2 .x13 key := ⟨_, rfl⟩
  have step2 : ClosedSingle c p 2 t2 t3 := by
    rw [state3]
    apply closedWrite b stable2 image2 2 pc2 .x13 key (by decide)
    intro m regs
    apply shift_right m (.Regidx 13) (.Regidx 13) 32 shifted (readR13 m _ (readPrepared regs (by decide) reg2_13)) _
    · change (wX_bits (.Regidx 13) (shifted >>> (32 : Nat))).run m = _
      rw [keyShift]
      rfl
  have event2 : observe c.base (siteAt 2) t2 = expectedEvent c 2 := rfl
  have stable3 : Stable p s t3 := by rw [state3]; exact stable_write stable2 c.base 2 .x13 key (by decide)
  have mem3 : t3.mem = s.mem := by rw [state3]; exact mem2
  have image3 : ImageMapped (p.view t3) c.base := MemStable.image (p := p) mem3 loaded
  have pc3 : t3.regs.get? .PC = some (sitePC c.base 3) := by rw [state3]; exact pc_after 2 3 t2 .x13 key (by decide)
  have reg3_10 := (show t3.regs.get? .x10 = t2.regs.get? .x10 from by rw [state3]; exact readAdvancedOther c.base 2 t2 .x13 .x10 key (by decide) (by decide) (by decide)).trans reg2_10
  have reg3_11 := (show t3.regs.get? .x11 = t2.regs.get? .x11 from by rw [state3]; exact readAdvancedOther c.base 2 t2 .x13 .x11 key (by decide) (by decide) (by decide)).trans reg2_11
  have reg3_13 : t3.regs.get? .x13 = some key := by rw [state3]; exact readAdvancedSame c.base 2 t2 .x13 key (by decide)
  obtain ⟨t4, state4⟩ : ∃ t, t = writeAdvanced c.base 3 t3 .x14 count := ⟨_, rfl⟩
  have step3 : ClosedSingle c p 3 t3 t4 := by
    rw [state4]
    have data : word p t3 c.countAddress = count := by
      unfold word
      rw [MemStable.view (p := p) mem3]
      exact b.countWord
    apply closedLoad b stable3 image3 3 pc3
      1304 (.Regidx 10) (.Regidx 14) .x14 (by decide) rfl c.state c.countAddress (rfl)
      (.count) count data count
    · intro m regs
      exact (readR10 m _ (readPrepared regs (by decide) reg3_10))
    · intro m
      rfl
  have event3 : observe c.base (siteAt 3) t3 = expectedEvent c 3 := by
    change Observation.mk _ _ ((t3.regs.get? .x10).map fun ptr => (false, ptr + 1304#64, 8)) = _
    rw [reg3_10]
    rfl
  have stable4 : Stable p s t4 := by rw [state4]; exact stable_write stable3 c.base 3 .x14 count (by decide)
  have mem4 : t4.mem = s.mem := by rw [state4]; exact mem3
  have image4 : ImageMapped (p.view t4) c.base := MemStable.image (p := p) mem4 loaded
  have pc4 : t4.regs.get? .PC = some (sitePC c.base 4) := by rw [state4]; exact pc_after 3 4 t3 .x14 count (by decide)
  have reg4_10 := (show t4.regs.get? .x10 = t3.regs.get? .x10 from by rw [state4]; exact readAdvancedOther c.base 3 t3 .x14 .x10 count (by decide) (by decide) (by decide)).trans reg3_10
  have reg4_11 := (show t4.regs.get? .x11 = t3.regs.get? .x11 from by rw [state4]; exact readAdvancedOther c.base 3 t3 .x14 .x11 count (by decide) (by decide) (by decide)).trans reg3_11
  have reg4_13 := (show t4.regs.get? .x13 = t3.regs.get? .x13 from by rw [state4]; exact readAdvancedOther c.base 3 t3 .x14 .x13 count (by decide) (by decide) (by decide)).trans reg3_13
  have reg4_14 : t4.regs.get? .x14 = some count := by rw [state4]; exact readAdvancedSame c.base 3 t3 .x14 count (by decide)
  have event4 : observe c.base (siteAt 4) t4 = expectedEvent c 4 := rfl
  have branch4 (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 4 t4).regs) :
      (executeScalar (siteAt 4).scalar).run m = .ok (.Retire_Success ()) (if c.lookup.inMap then m else put m .nextPC (sitePC c.base 23)) := by
    have target : sitePC c.base 4 + sign_extend (m := 64) (68#13) = sitePC c.base 23 := by
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl
    have jump := execute_bgeu m (sitePC c.base 4) key count (.Regidx 13) (.Regidx 14)
      68 _ (readPrepared regs (by decide) pc4) (readR13 m _ (readPrepared regs (by decide) reg4_13)) (readR14 m _ (readPrepared regs (by decide) reg4_14))
      target (aligned_offset c.base b.even 80 (by decide)) (b.profile m st).1
    by_cases h : c.lookup.inMap
    · have lt : key.toNat < count.toNat := c.lookup.compareKey.mpr h
      rw [if_pos lt] at jump
      simpa only [if_pos h] using jump
    · have lt : ¬ key.toNat < count.toNat := fun yes => h (c.lookup.compareKey.mp yes)
      rw [if_neg lt] at jump
      simpa only [if_neg h] using jump
  by_cases hMap : c.lookup.inMap
  · obtain ⟨t5, state5⟩ : ∃ t, t = fallthrough c.base 4 t4 := ⟨_, rfl⟩
    have step4 : ClosedSingle c p 4 t4 t5 := by
      rw [state5]
      apply closedFall b stable4 image4 4 pc4
      intro m st regs
      simpa only [if_pos hMap] using branch4 m st regs
    have stable5 : Stable p s t5 := by rw [state5]; exact stable_fallthrough stable4 c.base 4
    have mem5 : t5.mem = s.mem := by rw [state5]; exact mem4
    have image5 : ImageMapped (p.view t5) c.base := MemStable.image (p := p) mem5 loaded
    have pc5 : t5.regs.get? .PC = some (sitePC c.base 5) := by rw [state5, ← next_pc c.base 4 5 (by decide)]; exact read_put _ _ _
    have reg5_10 := (show t5.regs.get? .x10 = t4.regs.get? .x10 from by rw [state5]; exact readFall c.base 4 t4 .x10 (by decide) (by decide)).trans reg4_10
    have reg5_11 := (show t5.regs.get? .x11 = t4.regs.get? .x11 from by rw [state5]; exact readFall c.base 4 t4 .x11 (by decide) (by decide)).trans reg4_11
    have reg5_13 := (show t5.regs.get? .x13 = t4.regs.get? .x13 from by rw [state5]; exact readFall c.base 4 t4 .x13 (by decide) (by decide)).trans reg4_13
    have reg5_14 := (show t5.regs.get? .x14 = t4.regs.get? .x14 from by rw [state5]; exact readFall c.base 4 t4 .x14 (by decide) (by decide)).trans reg4_14
    obtain ⟨t6, state6⟩ : ∃ t, t = writeAdvanced c.base 5 t5 .x15 map := ⟨_, rfl⟩
    have step5 : ClosedSingle c p 5 t5 t6 := by
      rw [state6]
      have data : word p t5 c.mapFieldAddress = map := by
        unfold word
        rw [MemStable.view (p := p) mem5]
        exact b.mapWord
      apply closedLoad b stable5 image5 5 pc5
        1496 (.Regidx 10) (.Regidx 15) .x15 (by decide) rfl c.state c.mapFieldAddress (rfl)
        (.map) map data map
      · intro m regs
        exact (readR10 m _ (readPrepared regs (by decide) reg5_10))
      · intro m
        rfl
    have event5 : observe c.base (siteAt 5) t5 = expectedEvent c 5 := by
      change Observation.mk _ _ ((t5.regs.get? .x10).map fun ptr => (false, ptr + 1496#64, 8)) = _
      rw [reg5_10]
      rfl
    have stable6 : Stable p s t6 := by rw [state6]; exact stable_write stable5 c.base 5 .x15 map (by decide)
    have mem6 : t6.mem = s.mem := by rw [state6]; exact mem5
    have image6 : ImageMapped (p.view t6) c.base := MemStable.image (p := p) mem6 loaded
    have pc6 : t6.regs.get? .PC = some (sitePC c.base 6) := by rw [state6]; exact pc_after 5 6 t5 .x15 map (by decide)
    have reg6_10 := (show t6.regs.get? .x10 = t5.regs.get? .x10 from by rw [state6]; exact readAdvancedOther c.base 5 t5 .x15 .x10 map (by decide) (by decide) (by decide)).trans reg5_10
    have reg6_11 := (show t6.regs.get? .x11 = t5.regs.get? .x11 from by rw [state6]; exact readAdvancedOther c.base 5 t5 .x15 .x11 map (by decide) (by decide) (by decide)).trans reg5_11
    have reg6_13 := (show t6.regs.get? .x13 = t5.regs.get? .x13 from by rw [state6]; exact readAdvancedOther c.base 5 t5 .x15 .x13 map (by decide) (by decide) (by decide)).trans reg5_13
    have reg6_14 := (show t6.regs.get? .x14 = t5.regs.get? .x14 from by rw [state6]; exact readAdvancedOther c.base 5 t5 .x15 .x14 map (by decide) (by decide) (by decide)).trans reg5_14
    have reg6_15 : t6.regs.get? .x15 = some map := by rw [state6]; exact readAdvancedSame c.base 5 t5 .x15 map (by decide)
    obtain ⟨t7, state7⟩ : ∃ t, t = writeAdvanced c.base 6 t6 .x15 mapBase := ⟨_, rfl⟩
    have step6 : ClosedSingle c p 6 t6 t7 := by
      rw [state7]
      apply closedWrite b stable6 image6 6 pc6 .x15 mapBase (by decide)
      intro m regs
      apply ShellSize.RISCV64.execute_add m (.Regidx 15) (.Regidx 10) (.Regidx 15) map c.state _
      · exact (readR15 m _ (readPrepared regs (by decide) reg6_15))
      · exact (readR10 m _ (readPrepared regs (by decide) reg6_10))
      · rw [BitVec.add_comm map c.state]; rfl
    have event6 : observe c.base (siteAt 6) t6 = expectedEvent c 6 := rfl
    have stable7 : Stable p s t7 := by rw [state7]; exact stable_write stable6 c.base 6 .x15 mapBase (by decide)
    have mem7 : t7.mem = s.mem := by rw [state7]; exact mem6
    have image7 : ImageMapped (p.view t7) c.base := MemStable.image (p := p) mem7 loaded
    have pc7 : t7.regs.get? .PC = some (sitePC c.base 7) := by rw [state7]; exact pc_after 6 7 t6 .x15 mapBase (by decide)
    have reg7_10 := (show t7.regs.get? .x10 = t6.regs.get? .x10 from by rw [state7]; exact readAdvancedOther c.base 6 t6 .x15 .x10 mapBase (by decide) (by decide) (by decide)).trans reg6_10
    have reg7_11 := (show t7.regs.get? .x11 = t6.regs.get? .x11 from by rw [state7]; exact readAdvancedOther c.base 6 t6 .x15 .x11 mapBase (by decide) (by decide) (by decide)).trans reg6_11
    have reg7_13 := (show t7.regs.get? .x13 = t6.regs.get? .x13 from by rw [state7]; exact readAdvancedOther c.base 6 t6 .x15 .x13 mapBase (by decide) (by decide) (by decide)).trans reg6_13
    have reg7_14 := (show t7.regs.get? .x14 = t6.regs.get? .x14 from by rw [state7]; exact readAdvancedOther c.base 6 t6 .x15 .x14 mapBase (by decide) (by decide) (by decide)).trans reg6_14
    have reg7_15 : t7.regs.get? .x15 = some mapBase := by rw [state7]; exact readAdvancedSame c.base 6 t6 .x15 mapBase (by decide)
    obtain ⟨t8, state8⟩ : ∃ t, t = writeAdvanced c.base 7 t7 .x13 disp := ⟨_, rfl⟩
    have step7 : ClosedSingle c p 7 t7 t8 := by
      rw [state8]
      apply closedWrite b stable7 image7 7 pc7 .x13 disp (by decide)
      intro m regs
      apply shift_left m (.Regidx 13) (.Regidx 13) 2 key (readR13 m _ (readPrepared regs (by decide) reg7_13)) _
      · rfl
    have event7 : observe c.base (siteAt 7) t7 = expectedEvent c 7 := rfl
    have stable8 : Stable p s t8 := by rw [state8]; exact stable_write stable7 c.base 7 .x13 disp (by decide)
    have mem8 : t8.mem = s.mem := by rw [state8]; exact mem7
    have image8 : ImageMapped (p.view t8) c.base := MemStable.image (p := p) mem8 loaded
    have pc8 : t8.regs.get? .PC = some (sitePC c.base 8) := by rw [state8]; exact pc_after 7 8 t7 .x13 disp (by decide)
    have reg8_10 := (show t8.regs.get? .x10 = t7.regs.get? .x10 from by rw [state8]; exact readAdvancedOther c.base 7 t7 .x13 .x10 disp (by decide) (by decide) (by decide)).trans reg7_10
    have reg8_11 := (show t8.regs.get? .x11 = t7.regs.get? .x11 from by rw [state8]; exact readAdvancedOther c.base 7 t7 .x13 .x11 disp (by decide) (by decide) (by decide)).trans reg7_11
    have reg8_13 : t8.regs.get? .x13 = some disp := by rw [state8]; exact readAdvancedSame c.base 7 t7 .x13 disp (by decide)
    have reg8_14 := (show t8.regs.get? .x14 = t7.regs.get? .x14 from by rw [state8]; exact readAdvancedOther c.base 7 t7 .x13 .x14 disp (by decide) (by decide) (by decide)).trans reg7_14
    have reg8_15 := (show t8.regs.get? .x15 = t7.regs.get? .x15 from by rw [state8]; exact readAdvancedOther c.base 7 t7 .x13 .x15 disp (by decide) (by decide) (by decide)).trans reg7_15
    obtain ⟨t9, state9⟩ : ∃ t, t = writeAdvanced c.base 8 t8 .x15 c.mapAddress := ⟨_, rfl⟩
    have step8 : ClosedSingle c p 8 t8 t9 := by
      rw [state9]
      apply closedWrite b stable8 image8 8 pc8 .x15 c.mapAddress (by decide)
      intro m regs
      apply ShellSize.RISCV64.execute_add m (.Regidx 15) (.Regidx 13) (.Regidx 15) mapBase disp _
      · exact (readR15 m _ (readPrepared regs (by decide) reg8_15))
      · exact (readR13 m _ (readPrepared regs (by decide) reg8_13))
      · rw [mapSum]; rfl
    have event8 : observe c.base (siteAt 8) t8 = expectedEvent c 8 := rfl
    have stable9 : Stable p s t9 := by rw [state9]; exact stable_write stable8 c.base 8 .x15 c.mapAddress (by decide)
    have mem9 : t9.mem = s.mem := by rw [state9]; exact mem8
    have image9 : ImageMapped (p.view t9) c.base := MemStable.image (p := p) mem9 loaded
    have pc9 : t9.regs.get? .PC = some (sitePC c.base 9) := by rw [state9]; exact pc_after 8 9 t8 .x15 c.mapAddress (by decide)
    have reg9_10 := (show t9.regs.get? .x10 = t8.regs.get? .x10 from by rw [state9]; exact readAdvancedOther c.base 8 t8 .x15 .x10 c.mapAddress (by decide) (by decide) (by decide)).trans reg8_10
    have reg9_11 := (show t9.regs.get? .x11 = t8.regs.get? .x11 from by rw [state9]; exact readAdvancedOther c.base 8 t8 .x15 .x11 c.mapAddress (by decide) (by decide) (by decide)).trans reg8_11
    have reg9_14 := (show t9.regs.get? .x14 = t8.regs.get? .x14 from by rw [state9]; exact readAdvancedOther c.base 8 t8 .x15 .x14 c.mapAddress (by decide) (by decide) (by decide)).trans reg8_14
    have reg9_15 : t9.regs.get? .x15 = some c.mapAddress := by rw [state9]; exact readAdvancedSame c.base 8 t8 .x15 c.mapAddress (by decide)
    obtain ⟨t10, state10⟩ : ∃ t, t = writeAdvanced c.base 9 t9 .x15 row := ⟨_, rfl⟩
    have step9 : ClosedSingle c p 9 t9 t10 := by
      rw [state10]
      have data : mappedBytes (p.view t9) c.mapAddress 4 = index := by
        rw [MemStable.view (p := p) mem9]
        exact b.indexWord hMap
      apply closedLoad32 b stable9 image9 9 pc9
        0 (.Regidx 15) (.Regidx 15) .x15 (by decide) rfl c.mapAddress c.mapAddress (BitVec.add_zero _)
        (.index hMap) index data row
      · intro m regs
        exact (readR15 m _ (readPrepared regs (by decide) reg9_15))
      · intro m
        rfl
    have event9 : observe c.base (siteAt 9) t9 = expectedEvent c 9 := by
      change Observation.mk _ _ ((t9.regs.get? .x15).map fun ptr => (false, ptr, 4)) = _
      rw [reg9_15]
      rfl
    have stable10 : Stable p s t10 := by rw [state10]; exact stable_write stable9 c.base 9 .x15 row (by decide)
    have mem10 : t10.mem = s.mem := by rw [state10]; exact mem9
    have image10 : ImageMapped (p.view t10) c.base := MemStable.image (p := p) mem10 loaded
    have pc10 : t10.regs.get? .PC = some (sitePC c.base 10) := by rw [state10]; exact pc_after 9 10 t9 .x15 row (by decide)
    have reg10_10 := (show t10.regs.get? .x10 = t9.regs.get? .x10 from by rw [state10]; exact readAdvancedOther c.base 9 t9 .x15 .x10 row (by decide) (by decide) (by decide)).trans reg9_10
    have reg10_11 := (show t10.regs.get? .x11 = t9.regs.get? .x11 from by rw [state10]; exact readAdvancedOther c.base 9 t9 .x15 .x11 row (by decide) (by decide) (by decide)).trans reg9_11
    have reg10_14 := (show t10.regs.get? .x14 = t9.regs.get? .x14 from by rw [state10]; exact readAdvancedOther c.base 9 t9 .x15 .x14 row (by decide) (by decide) (by decide)).trans reg9_14
    have reg10_15 : t10.regs.get? .x15 = some row := by rw [state10]; exact readAdvancedSame c.base 9 t9 .x15 row (by decide)
    have event10 : observe c.base (siteAt 10) t10 = expectedEvent c 10 := rfl
    have branch10 (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 10 t10).regs) :
        (executeScalar (siteAt 10).scalar).run m = .ok (.Retire_Success ()) (if c.lookup.inRows then m else put m .nextPC (sitePC c.base 23)) := by
      have target : sitePC c.base 10 + sign_extend (m := 64) (50#13) = sitePC c.base 23 := by
        unfold sitePC
        rw [BitVec.add_assoc]
        rfl
      have jump := execute_bgeu m (sitePC c.base 10) row count (.Regidx 15) (.Regidx 14)
        50 _ (readPrepared regs (by decide) pc10) (readR15 m _ (readPrepared regs (by decide) reg10_15)) (readR14 m _ (readPrepared regs (by decide) reg10_14))
        target (aligned_offset c.base b.even 80 (by decide)) (b.profile m st).1
      by_cases h : c.lookup.inRows
      · have lt : row.toNat < count.toNat := c.lookup.compareIndex.mpr h
        rw [if_pos lt] at jump
        simpa only [if_pos h] using jump
      · have lt : ¬ row.toNat < count.toNat := fun yes => h (c.lookup.compareIndex.mp yes)
        rw [if_neg lt] at jump
        simpa only [if_neg h] using jump
    by_cases hRows : c.lookup.inRows
    · obtain ⟨t11, state11⟩ : ∃ t, t = fallthrough c.base 10 t10 := ⟨_, rfl⟩
      have step10 : ClosedSingle c p 10 t10 t11 := by
        rw [state11]
        apply closedFall b stable10 image10 10 pc10
        intro m st regs
        simpa only [if_pos hRows] using branch10 m st regs
      have stable11 : Stable p s t11 := by rw [state11]; exact stable_fallthrough stable10 c.base 10
      have mem11 : t11.mem = s.mem := by rw [state11]; exact mem10
      have image11 : ImageMapped (p.view t11) c.base := MemStable.image (p := p) mem11 loaded
      have pc11 : t11.regs.get? .PC = some (sitePC c.base 11) := by rw [state11, ← next_pc c.base 10 11 (by decide)]; exact read_put _ _ _
      have reg11_10 := (show t11.regs.get? .x10 = t10.regs.get? .x10 from by rw [state11]; exact readFall c.base 10 t10 .x10 (by decide) (by decide)).trans reg10_10
      have reg11_11 := (show t11.regs.get? .x11 = t10.regs.get? .x11 from by rw [state11]; exact readFall c.base 10 t10 .x11 (by decide) (by decide)).trans reg10_11
      have reg11_15 := (show t11.regs.get? .x15 = t10.regs.get? .x15 from by rw [state11]; exact readFall c.base 10 t10 .x15 (by decide) (by decide)).trans reg10_15
      obtain ⟨t12, state12⟩ : ∃ t, t = writeAdvanced c.base 11 t11 .x16 start := ⟨_, rfl⟩
      have step11 : ClosedSingle c p 11 t11 t12 := by
        rw [state12]
        have data : word p t11 c.startAddress = start := by
          unfold word
          rw [MemStable.view (p := p) mem11]
          exact b.startWord
        apply closedLoad b stable11 image11 11 pc11
          1296 (.Regidx 10) (.Regidx 16) .x16 (by decide) rfl c.state c.startAddress (rfl)
          (.start) start data start
        · intro m regs
          exact (readR10 m _ (readPrepared regs (by decide) reg11_10))
        · intro m
          rfl
      have event11 : observe c.base (siteAt 11) t11 = expectedEvent c 11 := by
        change Observation.mk _ _ ((t11.regs.get? .x10).map fun ptr => (false, ptr + 1296#64, 8)) = _
        rw [reg11_10]
        rfl
      have stable12 : Stable p s t12 := by rw [state12]; exact stable_write stable11 c.base 11 .x16 start (by decide)
      have mem12 : t12.mem = s.mem := by rw [state12]; exact mem11
      have image12 : ImageMapped (p.view t12) c.base := MemStable.image (p := p) mem12 loaded
      have pc12 : t12.regs.get? .PC = some (sitePC c.base 12) := by rw [state12]; exact pc_after 11 12 t11 .x16 start (by decide)
      have reg12_10 := (show t12.regs.get? .x10 = t11.regs.get? .x10 from by rw [state12]; exact readAdvancedOther c.base 11 t11 .x16 .x10 start (by decide) (by decide) (by decide)).trans reg11_10
      have reg12_11 := (show t12.regs.get? .x11 = t11.regs.get? .x11 from by rw [state12]; exact readAdvancedOther c.base 11 t11 .x16 .x11 start (by decide) (by decide) (by decide)).trans reg11_11
      have reg12_15 := (show t12.regs.get? .x15 = t11.regs.get? .x15 from by rw [state12]; exact readAdvancedOther c.base 11 t11 .x16 .x15 start (by decide) (by decide) (by decide)).trans reg11_15
      have reg12_16 : t12.regs.get? .x16 = some start := by rw [state12]; exact readAdvancedSame c.base 11 t11 .x16 start (by decide)
      obtain ⟨t13, state13⟩ : ∃ t, t = writeAdvanced c.base 12 t12 .x17 1680 := ⟨_, rfl⟩
      have step12 : ClosedSingle c p 12 t12 t13 := by
        rw [state13]
        apply closedWrite b stable12 image12 12 pc12 .x17 1680 (by decide)
        intro m regs
        apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 17) 1680 0
        · exact rfl
        · rfl
      have event12 : observe c.base (siteAt 12) t12 = expectedEvent c 12 := rfl
      have stable13 : Stable p s t13 := by rw [state13]; exact stable_write stable12 c.base 12 .x17 1680 (by decide)
      have mem13 : t13.mem = s.mem := by rw [state13]; exact mem12
      have image13 : ImageMapped (p.view t13) c.base := MemStable.image (p := p) mem13 loaded
      have pc13 : t13.regs.get? .PC = some (sitePC c.base 13) := by rw [state13]; exact pc_after 12 13 t12 .x17 1680 (by decide)
      have reg13_10 := (show t13.regs.get? .x10 = t12.regs.get? .x10 from by rw [state13]; exact readAdvancedOther c.base 12 t12 .x17 .x10 1680 (by decide) (by decide) (by decide)).trans reg12_10
      have reg13_11 := (show t13.regs.get? .x11 = t12.regs.get? .x11 from by rw [state13]; exact readAdvancedOther c.base 12 t12 .x17 .x11 1680 (by decide) (by decide) (by decide)).trans reg12_11
      have reg13_15 := (show t13.regs.get? .x15 = t12.regs.get? .x15 from by rw [state13]; exact readAdvancedOther c.base 12 t12 .x17 .x15 1680 (by decide) (by decide) (by decide)).trans reg12_15
      have reg13_16 := (show t13.regs.get? .x16 = t12.regs.get? .x16 from by rw [state13]; exact readAdvancedOther c.base 12 t12 .x17 .x16 1680 (by decide) (by decide) (by decide)).trans reg12_16
      have reg13_17 : t13.regs.get? .x17 = some 1680 := by rw [state13]; exact readAdvancedSame c.base 12 t12 .x17 1680 (by decide)
      obtain ⟨t14, state14⟩ : ∃ t, t = writeAdvanced c.base 13 t13 .x15 product := ⟨_, rfl⟩
      have step13 : ClosedSingle c p 13 t13 t14 := by
        rw [state14]
        apply closedWrite b stable13 image13 13 pc13 .x15 product (by decide)
        intro m regs
        apply ShellSize.RISCV64.execute_multiply m (.Regidx 15) (.Regidx 17) (.Regidx 15) row 1680 _
        · exact (readR15 m _ (readPrepared regs (by decide) reg13_15))
        · exact (readR17 m _ (readPrepared regs (by decide) reg13_17))
        · rfl
      have event13 : observe c.base (siteAt 13) t13 = expectedEvent c 13 := rfl
      have stable14 : Stable p s t14 := by rw [state14]; exact stable_write stable13 c.base 13 .x15 product (by decide)
      have mem14 : t14.mem = s.mem := by rw [state14]; exact mem13
      have image14 : ImageMapped (p.view t14) c.base := MemStable.image (p := p) mem14 loaded
      have pc14 : t14.regs.get? .PC = some (sitePC c.base 14) := by rw [state14]; exact pc_after 13 14 t13 .x15 product (by decide)
      have reg14_10 := (show t14.regs.get? .x10 = t13.regs.get? .x10 from by rw [state14]; exact readAdvancedOther c.base 13 t13 .x15 .x10 product (by decide) (by decide) (by decide)).trans reg13_10
      have reg14_11 := (show t14.regs.get? .x11 = t13.regs.get? .x11 from by rw [state14]; exact readAdvancedOther c.base 13 t13 .x15 .x11 product (by decide) (by decide) (by decide)).trans reg13_11
      have reg14_15 : t14.regs.get? .x15 = some product := by rw [state14]; exact readAdvancedSame c.base 13 t13 .x15 product (by decide)
      have reg14_16 := (show t14.regs.get? .x16 = t13.regs.get? .x16 from by rw [state14]; exact readAdvancedOther c.base 13 t13 .x15 .x16 product (by decide) (by decide) (by decide)).trans reg13_16
      obtain ⟨t15, state15⟩ : ∃ t, t = writeAdvanced c.base 14 t14 .x16 offset := ⟨_, rfl⟩
      have step14 : ClosedSingle c p 14 t14 t15 := by
        rw [state15]
        apply closedWrite b stable14 image14 14 pc14 .x16 offset (by decide)
        intro m regs
        apply ShellSize.RISCV64.execute_add m (.Regidx 16) (.Regidx 15) (.Regidx 16) start product _
        · exact (readR16 m _ (readPrepared regs (by decide) reg14_16))
        · exact (readR15 m _ (readPrepared regs (by decide) reg14_15))
        · rw [offsetWord]; rfl
      have event14 : observe c.base (siteAt 14) t14 = expectedEvent c 14 := rfl
      have stable15 : Stable p s t15 := by rw [state15]; exact stable_write stable14 c.base 14 .x16 offset (by decide)
      have mem15 : t15.mem = s.mem := by rw [state15]; exact mem14
      have image15 : ImageMapped (p.view t15) c.base := MemStable.image (p := p) mem15 loaded
      have pc15 : t15.regs.get? .PC = some (sitePC c.base 15) := by rw [state15]; exact pc_after 14 15 t14 .x16 offset (by decide)
      have reg15_10 := (show t15.regs.get? .x10 = t14.regs.get? .x10 from by rw [state15]; exact readAdvancedOther c.base 14 t14 .x16 .x10 offset (by decide) (by decide) (by decide)).trans reg14_10
      have reg15_11 := (show t15.regs.get? .x11 = t14.regs.get? .x11 from by rw [state15]; exact readAdvancedOther c.base 14 t14 .x16 .x11 offset (by decide) (by decide) (by decide)).trans reg14_11
      have reg15_16 : t15.regs.get? .x16 = some offset := by rw [state15]; exact readAdvancedSame c.base 14 t14 .x16 offset (by decide)
      obtain ⟨t16, state16⟩ : ∃ t, t = writeAdvanced c.base 15 t15 .x17 c.rowAddress := ⟨_, rfl⟩
      have step15 : ClosedSingle c p 15 t15 t16 := by
        rw [state16]
        apply closedWrite b stable15 image15 15 pc15 .x17 c.rowAddress (by decide)
        intro m regs
        apply ShellSize.RISCV64.execute_add m (.Regidx 10) (.Regidx 16) (.Regidx 17) c.state offset _
        · exact (readR10 m _ (readPrepared regs (by decide) reg15_10))
        · exact (readR16 m _ (readPrepared regs (by decide) reg15_16))
        · rfl
      have event15 : observe c.base (siteAt 15) t15 = expectedEvent c 15 := rfl
      have stable16 : Stable p s t16 := by rw [state16]; exact stable_write stable15 c.base 15 .x17 c.rowAddress (by decide)
      have mem16 : t16.mem = s.mem := by rw [state16]; exact mem15
      have image16 : ImageMapped (p.view t16) c.base := MemStable.image (p := p) mem16 loaded
      have pc16 : t16.regs.get? .PC = some (sitePC c.base 16) := by rw [state16]; exact pc_after 15 16 t15 .x17 c.rowAddress (by decide)
      have reg16_11 := (show t16.regs.get? .x11 = t15.regs.get? .x11 from by rw [state16]; exact readAdvancedOther c.base 15 t15 .x17 .x11 c.rowAddress (by decide) (by decide) (by decide)).trans reg15_11
      have reg16_16 := (show t16.regs.get? .x16 = t15.regs.get? .x16 from by rw [state16]; exact readAdvancedOther c.base 15 t15 .x17 .x16 c.rowAddress (by decide) (by decide) (by decide)).trans reg15_16
      have reg16_17 : t16.regs.get? .x17 = some c.rowAddress := by rw [state16]; exact readAdvancedSame c.base 15 t15 .x17 c.rowAddress (by decide)
      obtain ⟨t17, state17⟩ : ∃ t, t = writeAdvanced c.base 16 t16 .x5 (phase.setWidth 64) := ⟨_, rfl⟩
      have step16 : ClosedSingle c p 16 t16 t17 := by
        rw [state17]
        have data : mappedBytes (p.view t16) c.phaseAddress 4 = phase := by
          rw [MemStable.view (p := p) mem16]
          exact b.phaseWord hMap hRows
        apply closedLoad32 b stable16 image16 16 pc16
          4 (.Regidx 17) (.Regidx 5) .x5 (by decide) rfl c.rowAddress c.phaseAddress (rfl)
          (.phase hMap hRows) phase data (phase.setWidth 64)
        · intro m regs
          exact (readR17 m _ (readPrepared regs (by decide) reg16_17))
        · intro m
          rfl
      have event16 : observe c.base (siteAt 16) t16 = expectedEvent c 16 := by
        change Observation.mk _ _ ((t16.regs.get? .x17).map fun ptr => (false, ptr + 4#64, 4)) = _
        rw [reg16_17]
        rfl
      have stable17 : Stable p s t17 := by rw [state17]; exact stable_write stable16 c.base 16 .x5 (phase.setWidth 64) (by decide)
      have mem17 : t17.mem = s.mem := by rw [state17]; exact mem16
      have image17 : ImageMapped (p.view t17) c.base := MemStable.image (p := p) mem17 loaded
      have pc17 : t17.regs.get? .PC = some (sitePC c.base 17) := by rw [state17]; exact pc_after 16 17 t16 .x5 (phase.setWidth 64) (by decide)
      have reg17_5 : t17.regs.get? .x5 = some (phase.setWidth 64) := by rw [state17]; exact readAdvancedSame c.base 16 t16 .x5 (phase.setWidth 64) (by decide)
      have reg17_11 := (show t17.regs.get? .x11 = t16.regs.get? .x11 from by rw [state17]; exact readAdvancedOther c.base 16 t16 .x5 .x11 (phase.setWidth 64) (by decide) (by decide) (by decide)).trans reg16_11
      have reg17_16 := (show t17.regs.get? .x16 = t16.regs.get? .x16 from by rw [state17]; exact readAdvancedOther c.base 16 t16 .x5 .x16 (phase.setWidth 64) (by decide) (by decide) (by decide)).trans reg16_16
      have reg17_17 := (show t17.regs.get? .x17 = t16.regs.get? .x17 from by rw [state17]; exact readAdvancedOther c.base 16 t16 .x5 .x17 (phase.setWidth 64) (by decide) (by decide) (by decide)).trans reg16_17
      have event17 : observe c.base (siteAt 17) t17 = expectedEvent c 17 := rfl
      have branch17 (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 17 t17).regs) :
          (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ()) (if c.lookup.active then m else put m .nextPC (sitePC c.base 23)) := by
        have target : sitePC c.base 17 + sign_extend (m := 64) (24#13) = sitePC c.base 23 := by
          unfold sitePC
          rw [BitVec.add_assoc]
          rfl
        have jump := execute_beq m (sitePC c.base 17) (phase.setWidth 64) 0 (.Regidx 5) (.Regidx 0)
          24 _ (readPrepared regs (by decide) pc17) (readR5 m _ (readPrepared regs (by decide) reg17_5)) rfl
          target (aligned_offset c.base b.even 80 (by decide)) (b.profile m st).1
        by_cases hh : c.lookup.active
        · have neq : ¬((phase.setWidth 64) = 0) := fun eq => hh ((phase_eq_zero phase).mp eq)
          rw [if_neg neq] at jump
          rw [if_pos hh]
          exact jump
        · have eq : (phase.setWidth 64) = 0 := (phase_eq_zero phase).mpr (Classical.byContradiction hh)
          rw [if_pos eq] at jump
          rw [if_neg hh]
          exact jump
      by_cases hActive : c.lookup.active
      · obtain ⟨t18, state18⟩ : ∃ t, t = fallthrough c.base 17 t17 := ⟨_, rfl⟩
        have step17 : ClosedSingle c p 17 t17 t18 := by
          rw [state18]
          apply closedFall b stable17 image17 17 pc17
          intro m st regs
          simpa only [if_pos hActive] using branch17 m st regs
        have stable18 : Stable p s t18 := by rw [state18]; exact stable_fallthrough stable17 c.base 17
        have mem18 : t18.mem = s.mem := by rw [state18]; exact mem17
        have image18 : ImageMapped (p.view t18) c.base := MemStable.image (p := p) mem18 loaded
        have pc18 : t18.regs.get? .PC = some (sitePC c.base 18) := by rw [state18, ← next_pc c.base 17 18 (by decide)]; exact read_put _ _ _
        have reg18_11 := (show t18.regs.get? .x11 = t17.regs.get? .x11 from by rw [state18]; exact readFall c.base 17 t17 .x11 (by decide) (by decide)).trans reg17_11
        have reg18_16 := (show t18.regs.get? .x16 = t17.regs.get? .x16 from by rw [state18]; exact readFall c.base 17 t17 .x16 (by decide) (by decide)).trans reg17_16
        have reg18_17 := (show t18.regs.get? .x17 = t17.regs.get? .x17 from by rw [state18]; exact readFall c.base 17 t17 .x17 (by decide) (by decide)).trans reg17_17
        obtain ⟨t19, state19⟩ : ∃ t, t = writeAdvanced c.base 18 t18 .x5 flags := ⟨_, rfl⟩
        have step18 : ClosedSingle c p 18 t18 t19 := by
          rw [state19]
          have data : word p t18 c.flagsAddress = flags := by
            unfold word
            rw [MemStable.view (p := p) mem18]
            exact b.flagsWord hMap hRows hActive
          apply closedLoad b stable18 image18 18 pc18
            8 (.Regidx 17) (.Regidx 5) .x5 (by decide) rfl c.rowAddress c.flagsAddress (rfl)
            (.flags hMap hRows hActive) flags data flags
          · intro m regs
            exact (readR17 m _ (readPrepared regs (by decide) reg18_17))
          · intro m
            rfl
        have event18 : observe c.base (siteAt 18) t18 = expectedEvent c 18 := by
          change Observation.mk _ _ ((t18.regs.get? .x17).map fun ptr => (false, ptr + 8#64, 8)) = _
          rw [reg18_17]
          rfl
        have stable19 : Stable p s t19 := by rw [state19]; exact stable_write stable18 c.base 18 .x5 flags (by decide)
        have mem19 : t19.mem = s.mem := by rw [state19]; exact mem18
        have image19 : ImageMapped (p.view t19) c.base := MemStable.image (p := p) mem19 loaded
        have pc19 : t19.regs.get? .PC = some (sitePC c.base 19) := by rw [state19]; exact pc_after 18 19 t18 .x5 flags (by decide)
        have reg19_5 : t19.regs.get? .x5 = some flags := by rw [state19]; exact readAdvancedSame c.base 18 t18 .x5 flags (by decide)
        have reg19_11 := (show t19.regs.get? .x11 = t18.regs.get? .x11 from by rw [state19]; exact readAdvancedOther c.base 18 t18 .x5 .x11 flags (by decide) (by decide) (by decide)).trans reg18_11
        have reg19_16 := (show t19.regs.get? .x16 = t18.regs.get? .x16 from by rw [state19]; exact readAdvancedOther c.base 18 t18 .x5 .x16 flags (by decide) (by decide) (by decide)).trans reg18_16
        have reg19_17 := (show t19.regs.get? .x17 = t18.regs.get? .x17 from by rw [state19]; exact readAdvancedOther c.base 18 t18 .x5 .x17 flags (by decide) (by decide) (by decide)).trans reg18_17
        obtain ⟨t20, state20⟩ : ∃ t, t = writeAdvanced c.base 19 t19 .x5 masked := ⟨_, rfl⟩
        have step19 : ClosedSingle c p 19 t19 t20 := by
          rw [state20]
          apply closedWrite b stable19 image19 19 pc19 .x5 masked (by decide)
          intro m regs
          apply ShellSize.RISCV64.execute_andi m _ (.Regidx 5) (.Regidx 5) 1024 flags
          · exact (readR5 m _ (readPrepared regs (by decide) reg19_5))
          · rfl
        have event19 : observe c.base (siteAt 19) t19 = expectedEvent c 19 := rfl
        have stable20 : Stable p s t20 := by rw [state20]; exact stable_write stable19 c.base 19 .x5 masked (by decide)
        have mem20 : t20.mem = s.mem := by rw [state20]; exact mem19
        have image20 : ImageMapped (p.view t20) c.base := MemStable.image (p := p) mem20 loaded
        have pc20 : t20.regs.get? .PC = some (sitePC c.base 20) := by rw [state20]; exact pc_after 19 20 t19 .x5 masked (by decide)
        have reg20_5 : t20.regs.get? .x5 = some masked := by rw [state20]; exact readAdvancedSame c.base 19 t19 .x5 masked (by decide)
        have reg20_11 := (show t20.regs.get? .x11 = t19.regs.get? .x11 from by rw [state20]; exact readAdvancedOther c.base 19 t19 .x5 .x11 masked (by decide) (by decide) (by decide)).trans reg19_11
        have reg20_16 := (show t20.regs.get? .x16 = t19.regs.get? .x16 from by rw [state20]; exact readAdvancedOther c.base 19 t19 .x5 .x16 masked (by decide) (by decide) (by decide)).trans reg19_16
        have reg20_17 := (show t20.regs.get? .x17 = t19.regs.get? .x17 from by rw [state20]; exact readAdvancedOther c.base 19 t19 .x5 .x17 masked (by decide) (by decide) (by decide)).trans reg19_17
        have event20 : observe c.base (siteAt 20) t20 = expectedEvent c 20 := rfl
        have branch20 (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 20 t20).regs) :
            (executeScalar (siteAt 20).scalar).run m = .ok (.Retire_Success ()) (if c.lookup.quic then m else put m .nextPC (sitePC c.base 23)) := by
          have target : sitePC c.base 20 + sign_extend (m := 64) (12#13) = sitePC c.base 23 := by
            unfold sitePC
            rw [BitVec.add_assoc]
            rfl
          have jump := execute_beq m (sitePC c.base 20) masked 0 (.Regidx 5) (.Regidx 0)
            12 _ (readPrepared regs (by decide) pc20) (readR5 m _ (readPrepared regs (by decide) reg20_5)) rfl
            target (aligned_offset c.base b.even 80 (by decide)) (b.profile m st).1
          by_cases hh : c.lookup.quic
          · have neq : ¬(masked = 0) := fun eq => ((quic_mask flags).mpr hh) eq
            rw [if_neg neq] at jump
            rw [if_pos hh]
            exact jump
          · have eq : masked = 0 := Classical.byContradiction (fun nz => hh ((quic_mask flags).mp nz))
            rw [if_pos eq] at jump
            rw [if_neg hh]
            exact jump
        by_cases hQuic : c.lookup.quic
        · obtain ⟨t21, state21⟩ : ∃ t, t = fallthrough c.base 20 t20 := ⟨_, rfl⟩
          have step20 : ClosedSingle c p 20 t20 t21 := by
            rw [state21]
            apply closedFall b stable20 image20 20 pc20
            intro m st regs
            simpa only [if_pos hQuic] using branch20 m st regs
          have stable21 : Stable p s t21 := by rw [state21]; exact stable_fallthrough stable20 c.base 20
          have mem21 : t21.mem = s.mem := by rw [state21]; exact mem20
          have image21 : ImageMapped (p.view t21) c.base := MemStable.image (p := p) mem21 loaded
          have pc21 : t21.regs.get? .PC = some (sitePC c.base 21) := by rw [state21, ← next_pc c.base 20 21 (by decide)]; exact read_put _ _ _
          have reg21_11 := (show t21.regs.get? .x11 = t20.regs.get? .x11 from by rw [state21]; exact readFall c.base 20 t20 .x11 (by decide) (by decide)).trans reg20_11
          have reg21_16 := (show t21.regs.get? .x16 = t20.regs.get? .x16 from by rw [state21]; exact readFall c.base 20 t20 .x16 (by decide) (by decide)).trans reg20_16
          have reg21_17 := (show t21.regs.get? .x17 = t20.regs.get? .x17 from by rw [state21]; exact readFall c.base 20 t20 .x17 (by decide) (by decide)).trans reg20_17
          obtain ⟨t22, state22⟩ : ∃ t, t = writeAdvanced c.base 21 t21 .x5 bound := ⟨_, rfl⟩
          have step21 : ClosedSingle c p 21 t21 t22 := by
            rw [state22]
            have data : word p t21 c.handleAddress = bound := by
              unfold word
              rw [MemStable.view (p := p) mem21]
              exact b.boundWord hMap hRows hActive hQuic
            apply closedLoad b stable21 image21 21 pc21
              1664 (.Regidx 17) (.Regidx 5) .x5 (by decide) rfl c.rowAddress c.handleAddress (rfl)
              (.handle hMap hRows hActive hQuic) bound data bound
            · intro m regs
              exact (readR17 m _ (readPrepared regs (by decide) reg21_17))
            · intro m
              rfl
          have event21 : observe c.base (siteAt 21) t21 = expectedEvent c 21 := by
            change Observation.mk _ _ ((t21.regs.get? .x17).map fun ptr => (false, ptr + 1664#64, 8)) = _
            rw [reg21_17]
            rfl
          have stable22 : Stable p s t22 := by rw [state22]; exact stable_write stable21 c.base 21 .x5 bound (by decide)
          have mem22 : t22.mem = s.mem := by rw [state22]; exact mem21
          have image22 : ImageMapped (p.view t22) c.base := MemStable.image (p := p) mem22 loaded
          have pc22 : t22.regs.get? .PC = some (sitePC c.base 22) := by rw [state22]; exact pc_after 21 22 t21 .x5 bound (by decide)
          have reg22_5 : t22.regs.get? .x5 = some bound := by rw [state22]; exact readAdvancedSame c.base 21 t21 .x5 bound (by decide)
          have reg22_11 := (show t22.regs.get? .x11 = t21.regs.get? .x11 from by rw [state22]; exact readAdvancedOther c.base 21 t21 .x5 .x11 bound (by decide) (by decide) (by decide)).trans reg21_11
          have reg22_16 := (show t22.regs.get? .x16 = t21.regs.get? .x16 from by rw [state22]; exact readAdvancedOther c.base 21 t21 .x5 .x16 bound (by decide) (by decide) (by decide)).trans reg21_16
          have event22 : observe c.base (siteAt 22) t22 = expectedEvent c 22 := rfl
          have branch22 (m : Machine) (st : Stable p s m) (regs : m.regs = (prepared c.base 22 t22).regs) :
              (executeScalar (siteAt 22).scalar).run m = .ok (.Retire_Success ()) (if c.lookup.matches then put m .nextPC (sitePC c.base 24) else m) := by
            have target : sitePC c.base 22 + sign_extend (m := 64) (6#13) = sitePC c.base 24 := by
              unfold sitePC
              rw [BitVec.add_assoc]
              rfl
            have jump := execute_beq m (sitePC c.base 22) bound handle (.Regidx 5) (.Regidx 11)
              6 _ (readPrepared regs (by decide) pc22) (readR5 m _ (readPrepared regs (by decide) reg22_5)) (readR11 m _ (readPrepared regs (by decide) reg22_11))
              target (aligned_offset c.base b.even 82 (by decide)) (b.profile m st).1
            exact jump
          by_cases hMatches : c.lookup.matches
          · obtain ⟨t24, state24⟩ : ∃ t, t = jumpAdvanced c.base 22 t22 (sitePC c.base 24) := ⟨_, rfl⟩
            have step22 : ClosedSingle c p 22 t22 t24 := by
              rw [state24]
              apply closedJump b stable22 image22 22 pc22
              intro m st regs
              simpa only [if_pos hMatches] using branch22 m st regs
            have stable24 : Stable p s t24 := by rw [state24]; exact stable_branch stable22 c.base 22 (sitePC c.base 24)
            have mem24 : t24.mem = s.mem := by rw [state24]; exact mem22
            have image24 : ImageMapped (p.view t24) c.base := MemStable.image (p := p) mem24 loaded
            have pc24 : t24.regs.get? .PC = some (sitePC c.base 24) := by rw [state24]; exact read_put _ _ _
            have reg24_16 := (show t24.regs.get? .x16 = t22.regs.get? .x16 from by rw [state24]; exact readJumped c.base 22 t22 (sitePC c.base 24) .x16 (by decide) (by decide)).trans reg22_16
            have outcome : c.lookup.result = c.lookup.offset := by
              simp [Lookup.result, hMap, hRows, hActive, hQuic, hMatches]
            have value : t24.regs.get? .x16 = some (BitVec.ofNat 64 c.lookup.result) := by
              rw [outcome]
              exact reg24_16
            obtain ⟨f, finished, fs, status, changed⟩ := finish b stable24 image24 pc24 link mem24 value
            refine ⟨f, ?_, fs, status, changed⟩
            have imagePath : path c = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26] := by
              simp [path, Lookup.stage, hMap, hRows, hActive, hQuic, hMatches]
            simp only [imagePath, List.map_cons, List.map_nil]
            rw [← event0, ← event1, ← event2, ← event3, ← event4, ← event5, ← event6, ← event7, ← event8, ← event9, ← event10, ← event11, ← event12, ← event13, ← event14, ← event15, ← event16, ← event17, ← event18, ← event19, ← event20, ← event21, ← event22]
            exact step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons (step12.cons (step13.cons (step14.cons (step15.cons (step16.cons (step17.cons (step18.cons (step19.cons (step20.cons (step21.cons (step22.cons (finished)))))))))))))))))))))))
          · obtain ⟨t23, state23⟩ : ∃ t, t = fallthrough c.base 22 t22 := ⟨_, rfl⟩
            have step22 : ClosedSingle c p 22 t22 t23 := by
              rw [state23]
              apply closedFall b stable22 image22 22 pc22
              intro m st regs
              simpa only [if_neg hMatches] using branch22 m st regs
            have stable23 : Stable p s t23 := by rw [state23]; exact stable_fallthrough stable22 c.base 22
            have mem23 : t23.mem = s.mem := by rw [state23]; exact mem22
            have image23 : ImageMapped (p.view t23) c.base := MemStable.image (p := p) mem23 loaded
            have pc23 : t23.regs.get? .PC = some (sitePC c.base 23) := by rw [state23, ← next_pc c.base 22 23 (by decide)]; exact read_put _ _ _
            obtain ⟨t24, state24⟩ : ∃ t, t = writeAdvanced c.base 23 t23 .x16 0 := ⟨_, rfl⟩
            have step23 : ClosedSingle c p 23 t23 t24 := by
              rw [state24]
              apply closedWrite b stable23 image23 23 pc23 .x16 0 (by decide)
              intro m regs
              apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 16) 0 0
              · exact rfl
              · rfl
            have event23 : observe c.base (siteAt 23) t23 = expectedEvent c 23 := rfl
            have stable24 : Stable p s t24 := by rw [state24]; exact stable_write stable23 c.base 23 .x16 0 (by decide)
            have mem24 : t24.mem = s.mem := by rw [state24]; exact mem23
            have image24 : ImageMapped (p.view t24) c.base := MemStable.image (p := p) mem24 loaded
            have pc24 : t24.regs.get? .PC = some (sitePC c.base 24) := by rw [state24]; exact pc_after 23 24 t23 .x16 0 (by decide)
            have reg24_16 : t24.regs.get? .x16 = some 0 := by rw [state24]; exact readAdvancedSame c.base 23 t23 .x16 0 (by decide)
            have outcome : c.lookup.result = 0 := by
              simp [Lookup.result, hMap, hRows, hActive, hQuic, hMatches]
            have value : t24.regs.get? .x16 = some (BitVec.ofNat 64 c.lookup.result) := by
              rw [outcome]
              exact reg24_16
            obtain ⟨f, finished, fs, status, changed⟩ := finish b stable24 image24 pc24 link mem24 value
            refine ⟨f, ?_, fs, status, changed⟩
            have imagePath : path c = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26] := by
              simp [path, Lookup.stage, hMap, hRows, hActive, hQuic, hMatches]
            simp only [imagePath, List.map_cons, List.map_nil]
            rw [← event0, ← event1, ← event2, ← event3, ← event4, ← event5, ← event6, ← event7, ← event8, ← event9, ← event10, ← event11, ← event12, ← event13, ← event14, ← event15, ← event16, ← event17, ← event18, ← event19, ← event20, ← event21, ← event22, ← event23]
            exact step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons (step12.cons (step13.cons (step14.cons (step15.cons (step16.cons (step17.cons (step18.cons (step19.cons (step20.cons (step21.cons (step22.cons (step23.cons (finished))))))))))))))))))))))))
        · obtain ⟨t23, state23⟩ : ∃ t, t = jumpAdvanced c.base 20 t20 (sitePC c.base 23) := ⟨_, rfl⟩
          have step20 : ClosedSingle c p 20 t20 t23 := by
            rw [state23]
            apply closedJump b stable20 image20 20 pc20
            intro m st regs
            simpa only [if_neg hQuic] using branch20 m st regs
          have stable23 : Stable p s t23 := by rw [state23]; exact stable_branch stable20 c.base 20 (sitePC c.base 23)
          have mem23 : t23.mem = s.mem := by rw [state23]; exact mem20
          have image23 : ImageMapped (p.view t23) c.base := MemStable.image (p := p) mem23 loaded
          have pc23 : t23.regs.get? .PC = some (sitePC c.base 23) := by rw [state23]; exact read_put _ _ _
          obtain ⟨t24, state24⟩ : ∃ t, t = writeAdvanced c.base 23 t23 .x16 0 := ⟨_, rfl⟩
          have step23 : ClosedSingle c p 23 t23 t24 := by
            rw [state24]
            apply closedWrite b stable23 image23 23 pc23 .x16 0 (by decide)
            intro m regs
            apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 16) 0 0
            · exact rfl
            · rfl
          have event23 : observe c.base (siteAt 23) t23 = expectedEvent c 23 := rfl
          have stable24 : Stable p s t24 := by rw [state24]; exact stable_write stable23 c.base 23 .x16 0 (by decide)
          have mem24 : t24.mem = s.mem := by rw [state24]; exact mem23
          have image24 : ImageMapped (p.view t24) c.base := MemStable.image (p := p) mem24 loaded
          have pc24 : t24.regs.get? .PC = some (sitePC c.base 24) := by rw [state24]; exact pc_after 23 24 t23 .x16 0 (by decide)
          have reg24_16 : t24.regs.get? .x16 = some 0 := by rw [state24]; exact readAdvancedSame c.base 23 t23 .x16 0 (by decide)
          have outcome : c.lookup.result = 0 := by
            simp [Lookup.result, hMap, hRows, hActive, hQuic]
          have value : t24.regs.get? .x16 = some (BitVec.ofNat 64 c.lookup.result) := by
            rw [outcome]
            exact reg24_16
          obtain ⟨f, finished, fs, status, changed⟩ := finish b stable24 image24 pc24 link mem24 value
          refine ⟨f, ?_, fs, status, changed⟩
          have imagePath : path c = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 23, 24, 25, 26] := by
            simp [path, Lookup.stage, hMap, hRows, hActive, hQuic]
          simp only [imagePath, List.map_cons, List.map_nil]
          rw [← event0, ← event1, ← event2, ← event3, ← event4, ← event5, ← event6, ← event7, ← event8, ← event9, ← event10, ← event11, ← event12, ← event13, ← event14, ← event15, ← event16, ← event17, ← event18, ← event19, ← event20, ← event23]
          exact step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons (step12.cons (step13.cons (step14.cons (step15.cons (step16.cons (step17.cons (step18.cons (step19.cons (step20.cons (step23.cons (finished))))))))))))))))))))))
      · obtain ⟨t23, state23⟩ : ∃ t, t = jumpAdvanced c.base 17 t17 (sitePC c.base 23) := ⟨_, rfl⟩
        have step17 : ClosedSingle c p 17 t17 t23 := by
          rw [state23]
          apply closedJump b stable17 image17 17 pc17
          intro m st regs
          simpa only [if_neg hActive] using branch17 m st regs
        have stable23 : Stable p s t23 := by rw [state23]; exact stable_branch stable17 c.base 17 (sitePC c.base 23)
        have mem23 : t23.mem = s.mem := by rw [state23]; exact mem17
        have image23 : ImageMapped (p.view t23) c.base := MemStable.image (p := p) mem23 loaded
        have pc23 : t23.regs.get? .PC = some (sitePC c.base 23) := by rw [state23]; exact read_put _ _ _
        obtain ⟨t24, state24⟩ : ∃ t, t = writeAdvanced c.base 23 t23 .x16 0 := ⟨_, rfl⟩
        have step23 : ClosedSingle c p 23 t23 t24 := by
          rw [state24]
          apply closedWrite b stable23 image23 23 pc23 .x16 0 (by decide)
          intro m regs
          apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 16) 0 0
          · exact rfl
          · rfl
        have event23 : observe c.base (siteAt 23) t23 = expectedEvent c 23 := rfl
        have stable24 : Stable p s t24 := by rw [state24]; exact stable_write stable23 c.base 23 .x16 0 (by decide)
        have mem24 : t24.mem = s.mem := by rw [state24]; exact mem23
        have image24 : ImageMapped (p.view t24) c.base := MemStable.image (p := p) mem24 loaded
        have pc24 : t24.regs.get? .PC = some (sitePC c.base 24) := by rw [state24]; exact pc_after 23 24 t23 .x16 0 (by decide)
        have reg24_16 : t24.regs.get? .x16 = some 0 := by rw [state24]; exact readAdvancedSame c.base 23 t23 .x16 0 (by decide)
        have outcome : c.lookup.result = 0 := by
          simp [Lookup.result, hMap, hRows, hActive]
        have value : t24.regs.get? .x16 = some (BitVec.ofNat 64 c.lookup.result) := by
          rw [outcome]
          exact reg24_16
        obtain ⟨f, finished, fs, status, changed⟩ := finish b stable24 image24 pc24 link mem24 value
        refine ⟨f, ?_, fs, status, changed⟩
        have imagePath : path c = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 23, 24, 25, 26] := by
          simp [path, Lookup.stage, hMap, hRows, hActive]
        simp only [imagePath, List.map_cons, List.map_nil]
        rw [← event0, ← event1, ← event2, ← event3, ← event4, ← event5, ← event6, ← event7, ← event8, ← event9, ← event10, ← event11, ← event12, ← event13, ← event14, ← event15, ← event16, ← event17, ← event23]
        exact step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step11.cons (step12.cons (step13.cons (step14.cons (step15.cons (step16.cons (step17.cons (step23.cons (finished)))))))))))))))))))
    · obtain ⟨t23, state23⟩ : ∃ t, t = jumpAdvanced c.base 10 t10 (sitePC c.base 23) := ⟨_, rfl⟩
      have step10 : ClosedSingle c p 10 t10 t23 := by
        rw [state23]
        apply closedJump b stable10 image10 10 pc10
        intro m st regs
        simpa only [if_neg hRows] using branch10 m st regs
      have stable23 : Stable p s t23 := by rw [state23]; exact stable_branch stable10 c.base 10 (sitePC c.base 23)
      have mem23 : t23.mem = s.mem := by rw [state23]; exact mem10
      have image23 : ImageMapped (p.view t23) c.base := MemStable.image (p := p) mem23 loaded
      have pc23 : t23.regs.get? .PC = some (sitePC c.base 23) := by rw [state23]; exact read_put _ _ _
      obtain ⟨t24, state24⟩ : ∃ t, t = writeAdvanced c.base 23 t23 .x16 0 := ⟨_, rfl⟩
      have step23 : ClosedSingle c p 23 t23 t24 := by
        rw [state24]
        apply closedWrite b stable23 image23 23 pc23 .x16 0 (by decide)
        intro m regs
        apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 16) 0 0
        · exact rfl
        · rfl
      have event23 : observe c.base (siteAt 23) t23 = expectedEvent c 23 := rfl
      have stable24 : Stable p s t24 := by rw [state24]; exact stable_write stable23 c.base 23 .x16 0 (by decide)
      have mem24 : t24.mem = s.mem := by rw [state24]; exact mem23
      have image24 : ImageMapped (p.view t24) c.base := MemStable.image (p := p) mem24 loaded
      have pc24 : t24.regs.get? .PC = some (sitePC c.base 24) := by rw [state24]; exact pc_after 23 24 t23 .x16 0 (by decide)
      have reg24_16 : t24.regs.get? .x16 = some 0 := by rw [state24]; exact readAdvancedSame c.base 23 t23 .x16 0 (by decide)
      have outcome : c.lookup.result = 0 := by
        simp [Lookup.result, hMap, hRows]
      have value : t24.regs.get? .x16 = some (BitVec.ofNat 64 c.lookup.result) := by
        rw [outcome]
        exact reg24_16
      obtain ⟨f, finished, fs, status, changed⟩ := finish b stable24 image24 pc24 link mem24 value
      refine ⟨f, ?_, fs, status, changed⟩
      have imagePath : path c = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26] := by
        simp [path, Lookup.stage, hMap, hRows]
      simp only [imagePath, List.map_cons, List.map_nil]
      rw [← event0, ← event1, ← event2, ← event3, ← event4, ← event5, ← event6, ← event7, ← event8, ← event9, ← event10, ← event23]
      exact step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step5.cons (step6.cons (step7.cons (step8.cons (step9.cons (step10.cons (step23.cons (finished))))))))))))
  · obtain ⟨t23, state23⟩ : ∃ t, t = jumpAdvanced c.base 4 t4 (sitePC c.base 23) := ⟨_, rfl⟩
    have step4 : ClosedSingle c p 4 t4 t23 := by
      rw [state23]
      apply closedJump b stable4 image4 4 pc4
      intro m st regs
      simpa only [if_neg hMap] using branch4 m st regs
    have stable23 : Stable p s t23 := by rw [state23]; exact stable_branch stable4 c.base 4 (sitePC c.base 23)
    have mem23 : t23.mem = s.mem := by rw [state23]; exact mem4
    have image23 : ImageMapped (p.view t23) c.base := MemStable.image (p := p) mem23 loaded
    have pc23 : t23.regs.get? .PC = some (sitePC c.base 23) := by rw [state23]; exact read_put _ _ _
    obtain ⟨t24, state24⟩ : ∃ t, t = writeAdvanced c.base 23 t23 .x16 0 := ⟨_, rfl⟩
    have step23 : ClosedSingle c p 23 t23 t24 := by
      rw [state24]
      apply closedWrite b stable23 image23 23 pc23 .x16 0 (by decide)
      intro m regs
      apply ShellSize.RISCV64.execute_addi m _ (.Regidx 0) (.Regidx 16) 0 0
      · exact rfl
      · rfl
    have event23 : observe c.base (siteAt 23) t23 = expectedEvent c 23 := rfl
    have stable24 : Stable p s t24 := by rw [state24]; exact stable_write stable23 c.base 23 .x16 0 (by decide)
    have mem24 : t24.mem = s.mem := by rw [state24]; exact mem23
    have image24 : ImageMapped (p.view t24) c.base := MemStable.image (p := p) mem24 loaded
    have pc24 : t24.regs.get? .PC = some (sitePC c.base 24) := by rw [state24]; exact pc_after 23 24 t23 .x16 0 (by decide)
    have reg24_16 : t24.regs.get? .x16 = some 0 := by rw [state24]; exact readAdvancedSame c.base 23 t23 .x16 0 (by decide)
    have outcome : c.lookup.result = 0 := by
      simp [Lookup.result, hMap]
    have value : t24.regs.get? .x16 = some (BitVec.ofNat 64 c.lookup.result) := by
      rw [outcome]
      exact reg24_16
    obtain ⟨f, finished, fs, status, changed⟩ := finish b stable24 image24 pc24 link mem24 value
    refine ⟨f, ?_, fs, status, changed⟩
    have imagePath : path c = [0, 1, 2, 3, 4, 23, 24, 25, 26] := by
      simp [path, Lookup.stage, hMap]
    simp only [imagePath, List.map_cons, List.map_nil]
    rw [← event0, ← event1, ← event2, ← event3, ← event4, ← event23]
    exact step0.cons (step1.cons (step2.cons (step3.cons (step4.cons (step23.cons (finished))))))

end Libp2p.QConnOf.RISCV64
