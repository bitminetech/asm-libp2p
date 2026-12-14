import Proofs.OutDropARM64Return

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (ambient write8_perm)

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem Retires.append {base : Addr} {s t u : State} {a b : List Event}
    (first : Retires base a s t) (second : Retires base b t u) :
    Retires base (a ++ b) s u := by
  induction first with
  | done => exact second
  | next one _ ih => exact .next one (ih second)

theorem rejection {base : Addr} {s : State} (e : Entry base s)
    (invalid : ¬ accepts (length s) (count s)) :
    ∃ t, Run base s t ∧ ABI s t ∧
      t.mem = savedFrame s [0,1] ∧ t.readReg64 .x0 = 1 ∧ ambient t = ambient s := by
  let large := capacity < length s
  let t := (setupState base s (if large then 5 else 7)).setPC (site base 23)
  have hm : t.mem = savedFrame s [0,1] := by
    by_cases h : large <;> simp only [t, h, if_true, if_false] <;> rfl
  have sp : t.sp = frame s := by
    by_cases h : large <;> simp only [t, h, if_true, if_false] <;> rfl
  have live : t.status = .Running := by
    by_cases h : large <;> simp only [t, h, if_true, if_false] <;> exact e.running
  have before : Retires base
      ((if large then [0,1,2,3,4,5] else [0,1,2,3,4,5,6,7]).map (wrapperEvent base s)) s t := by
    by_cases h : large
    · have len := branchLength e
      rw [if_pos (show capacity < length s from h)] at len
      simp only [h, if_true]
      have finish : Retires base [] ((setupState base s 5).setPC (site base 23)) t := by
        simp only [t, h, if_true]
        exact .done _
      exact .next (stackOpening e) (.next (setFramePointer e) (.next (loadCount e)
        (.next (loadLength e) (.next (compareLength e) (.next len finish)))))
    · have len := branchLength e
      rw [if_neg (show ¬ capacity < length s from h)] at len
      have wrong : length s < count s := by
        exact Nat.lt_of_not_ge (fun order => invalid ⟨order, Nat.le_of_not_gt h⟩)
      have cnt := branchCount e
      rw [if_pos wrong] at cnt
      simp only [h, if_false]
      have finish : Retires base [] ((setupState base s 7).setPC (site base 23)) t := by
        simp only [t, h, if_false]
        exact .done _
      exact .next (stackOpening e) (.next (setFramePointer e) (.next (loadCount e)
        (.next (loadLength e) (.next (compareLength e) (.next len
          (.next (compareCount e) (.next cnt finish)))))))
  let ready := (t.writeReg64 .x0 1).setPC (site base 24)
  let final := (restore base s ready).setPC (s.readReg64 .lr)
  have loaded : HasImage base ready.mem := hm ▸ wrapperImage e [0,1]
  have mark : Step base t ready (wrapperEvent base s 23) := by
    apply pureWrapper (s := t) 23 loaded live rfl
    · rfl
    · trivial
    · change (t.writeReg64 .x0 1).advancePC = _
      simp [State.advancePC, State.setPC, State.writeReg64, ready, t, site, BitVec.add_assoc]
    · rfl
  have rf : ready.mem.canRead (slot s 0) 8 = true :=
    hm ▸ savedRead s [0,1] _ _ (e.stackRead 0)
  have rl : ready.mem.canRead (slot s 1) 8 = true :=
    hm ▸ savedRead s [0,1] _ _ (e.stackRead 1)
  have wf : ready.mem.read64 (slot s 0) = s.readReg64 .x29 :=
    hm ▸ recall_once s [] [1] 0 (by decide)
  have wl : ready.mem.read64 (slot s 1) = s.readReg64 .lr :=
    hm ▸ recall_once s [0] [] 1 (by decide)
  have finish := restoreRun e (t := ready) rfl sp live loaded rf rl wf wl
  have trail : trace base s =
      ((if large then [0,1,2,3,4,5] else [0,1,2,3,4,5,6,7]).map (wrapperEvent base s)) ++
      ([23,24,25].map (wrapperEvent base s)) := by
    by_cases h : large
    · simp [trace, large] at h
      simp [trace, large, h]
    · have noLarge : ¬ capacity < length s := h
      have wrong : length s < count s := by
        exact Nat.lt_of_not_ge (fun order => invalid ⟨order, Nat.le_of_not_gt h⟩)
      simp [trace, large, noLarge, wrong]
  refine ⟨final, ?_, ?_, hm, rfl, ?_⟩
  · unfold Run
    rw [trail]
    exact before.append (.next mark finish)
  · refine ⟨rfl, rfl, live.trans e.running.symm, ?_⟩
    intro i bound
    by_cases fp : i = 29#5
    · subst i; simp [final, restore, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
    by_cases lr : i = 30#5
    · subst i; simp [final, restore, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPC]
    by_cases h : large
    all_goals
      simp [final, restore, ready, t, h, setupState, State.readReg64, State.writeReg64,
        RegFile.read, RegFile.write, State.setPC, fp, lr, show i ≠ 0#5 by intro k; rw [k] at bound; exact (by decide : ¬ 12 ≤ (0#5).toNat) bound,
        show i ≠ 9#5 by intro k; rw [k] at bound; exact (by decide : ¬ 12 ≤ (9#5).toNat) bound,
        show i ≠ 10#5 by intro k; rw [k] at bound; exact (by decide : ¬ 12 ≤ (10#5).toNat) bound]
  · by_cases h : large <;> simp [ambient, final, restore, ready, t, h, setupState,
      State.writeReg64, State.setPC]

private theorem payload_nat_offset {base : Addr} {s : State} (e : Entry base s)
    {i : Nat} (inside : i < capacity) :
    (state s + 8#64).toNat + i < 2^64 := by
  rw [payload_nat e]
  have := e.stateFits
  omega

private theorem payload_before {base : Addr} {s : State} (e : Entry base s) (i : Nat)
    (inside : i < capacity) :
    Copy.ARM64.byteView (calleeState base s).mem ((state s + 8#64).toNat + i) = bytes s i := by
  have span : Span (state s) (8 + capacity) (state s + 8#64 + BitVec.ofNat 64 i) :=
    subspan (offset := 8) (by omega) ⟨i, inside, rfl⟩
  have same := savedAgree s savedJob e.stateFrame _ span
  unfold Copy.ARM64.byteView bytes
  rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact congrArg UInt8.ofBitVec (Agree.read8 same)

private theorem length_payload_apart (s : State) :
    Disjoint (state s + 8#64) capacity (state s) 8 := by
  rintro a ⟨i, bound, atI⟩ ⟨j, before, atJ⟩
  have sub := congrArg BitVec.toNat ((BitVec.add_right_inj (state s)).mp
    (show state s + (8#64 + BitVec.ofNat 64 i) = state s + BitVec.ofNat 64 j by
      rw [← BitVec.add_assoc, ← atI, ← atJ]))
  have ki : 8 + i < 2^64 := by unfold capacity at bound; omega
  have kj : j < 2^64 := by omega
  change (BitVec.ofNat 64 8 + BitVec.ofNat 64 i).toNat = (BitVec.ofNat 64 j).toNat at sub
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ki,
    Nat.mod_eq_of_lt kj] at sub
  omega

private theorem afterLength {base : Addr} {s t : State} (e : Entry base s)
    (valid : accepts (length s) (count s))
    (shadow : Copy.ARM64.Shadow t.mem
      (Copy.runJob (Copy.ARM64.byteView (calleeState base s).mem)
        (job (length s) (count s)) (slot s 8).toNat (state s + 8#64).toNat).2) :
    ∀ i : Fin capacity,
      UInt8.ofBitVec ((t.mem.write64 (state s) (update s)).read8
        (state s + 8#64 + BitVec.ofNat 64 i.val)) =
        payload (bytes s) (length s) (count s) i.val := by
  intro i
  have agree : Agree (t.mem.write64 (state s) (update s)) t.mem
      (state s + 8#64) capacity :=
    Agree.write64 (fun _ _ => rfl) (length_payload_apart s)
  rw [agree.atByte i]
  have outcome := shadow _ (payload_nat_offset e i.isLt)
  have model := (copy_payload (source := (slot s 8).toNat)
    (state := (state s + 8#64).toNat) valid
    (Copy.ARM64.byteView (calleeState base s).mem)).2 i.val
  simp only [Copy.ARM64.byteView, BitVec.ofNat_add, BitVec.ofNat_toNat,
    BitVec.setWidth_eq] at outcome
  rw [outcome, model]
  unfold payload
  split
  · rename_i guard
    exact payload_before e _ (by have := guard.2.2; have := valid.2; omega)
  · exact payload_before e _ i.isLt

theorem savedOutside (s : State) (is : List (Fin 11)) (a : Addr)
    (outside : ¬ Span (frame s) 96 a) : (savedFrame s is).read8 a = s.mem.read8 a := by
  have sep : Disjoint a 1 (frame s) 96 := by
    rintro p ⟨i, fit, addr⟩ inside
    have zero : i = 0 := by omega
    subst i
    have same : p = a := addr.trans (BitVec.add_zero _)
    exact outside (same ▸ inside)
  exact Agree.read8 ((savedAgree s is sep).first)

private theorem within_span (base : Addr) (len a : Nat)
    (ready : Copy.Within base.toNat len a) : Span base len (BitVec.ofNat 64 a) := by
  have off : a = base.toNat + (a - base.toNat) := by unfold Copy.Within at ready; omega
  refine ⟨a-base.toNat, by unfold Copy.Within at ready; omega, ?_⟩
  conv => lhs; rw [off, BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem copyFrameRead {base : Addr} {s t : State}
    (valid : accepts (length s) (count s))
    (shadow : Copy.ARM64.Shadow t.mem
      (Copy.runJob (Copy.ARM64.byteView (calleeState base s).mem)
        (job (length s) (count s)) (slot s 8).toNat (state s + 8#64).toNat).2)
    (a : Addr) (outside : ¬ Span (state s + 8#64) (length s-count s) a) :
    t.mem.read8 a = (savedFrame s savedJob).read8 a := by
  have known := shadow a.toNat a.isLt
  have out : ¬ Copy.Within (state s + 8#64).toNat (length s-count s) a.toNat := by
    intro h
    have span := within_span (state s + 8#64) (length s-count s) a.toNat h
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at span
    exact outside span
  simp only [Copy.runJob, copy_plan valid, Copy.reference, if_neg out, Copy.ARM64.byteView,
    BitVec.ofNat_toNat, BitVec.setWidth_eq] at known
  exact congrArg UInt8.toBitVec known

theorem acceptance {base : Addr} {s : State} (e : Entry base s)
    (valid : accepts (length s) (count s)) :
    ∃ t, Run base s t ∧ ABI s t ∧ Result s t ∧ ambient t = ambient s ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧
      (∀ a, ¬ Span (frame s) 96 a → ¬ StateWrite s a → t.mem.read8 a = s.mem.read8 a) := by
  obtain ⟨mid, nested, copy, cabi, code, perm, shadow⟩ := invoke e valid
  let written := mid.mem.write64 (state s) (update s)
  let args := ((mid.writeReg64 .x9 (state s)).writeReg64 .x10 (update s)).setMem written
  let ready := args.setPC (site base 24)
  let final := (restore base s ready).setPC (s.readReg64 .lr)
  have write := writeLengthRun e copy cabi code perm
  have changedFrame (i : Fin 12) :
      Agree written (savedFrame s savedJob) (slot s i.val) 8 := by
    apply (slot_copy_frame e copy i).write64
    intro a here len
    obtain ⟨n, bound, addr⟩ := len
    exact e.stateFrame a ⟨n, Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _), addr⟩ (slotSpan s i here)
  have loaded : HasImage base ready.mem := by
    intro i
    obtain ⟨even, exec, bits⟩ := copy_wrapper_image e copy i
    have agree : Agree ready.mem mid.mem (site base i.val) 4 := by
      apply Agree.write64 (fun _ _ => rfl)
      intro a code len
      obtain ⟨n, bound, addr⟩ := len
      exact e.stateWrapper a ⟨n, Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _), addr⟩
        (subspan (offset := 4*i.val) (by have := i.isLt; omega) code)
    exact ⟨even, agree.canExec.trans exec, agree.read32.trans bits⟩
  have rf : ready.mem.canRead (slot s 0) 8 = true :=
    (changedFrame 0).canRead.trans (savedRead s savedJob _ _ (e.stackRead 0))
  have rl : ready.mem.canRead (slot s 1) 8 = true :=
    (changedFrame 1).canRead.trans (savedRead s savedJob _ _ (e.stackRead 1))
  have wf : ready.mem.read64 (slot s 0) = s.readReg64 .x29 :=
    (changedFrame 0).read64.trans (recall_once s [] [1,9,10,2,3,4,5,6,7] 0 (by decide))
  have wl : ready.mem.read64 (slot s 1) = s.readReg64 .lr :=
    (changedFrame 1).read64.trans (recall_once s [0] [9,10,2,3,4,5,6,7] 1 (by decide))
  have sp : ready.sp = frame s := congrArg State.sp cabi.2.2.1
  have live : ready.status = .Running := cabi.2.1
  have finish := restoreRun e (t := ready) rfl sp live loaded rf rl wf wl
  refine ⟨final, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Run trace
    rw [if_neg (Nat.not_lt_of_ge valid.2), if_neg (Nat.not_lt_of_ge valid.1)]
    change Retires base (((List.range 19).map (wrapperEvent base s) ++
      Copy.ARM64.callTrace (callee base) (calleeState base s)) ++
      [19,20,21,22,24,25].map (wrapperEvent base s)) s final
    exact ((prefixRun e valid).append nested).append
      (show Retires base ([19,20,21,22].map (wrapperEvent base s) ++
          [24,25].map (wrapperEvent base s)) mid final from write.append finish)
  · refine ⟨rfl, rfl, live.trans e.running.symm, ?_⟩
    intro i bound
    by_cases fp : i = 29#5
    · subst i; rfl
    by_cases lr : i = 30#5
    · subst i; rfl
    have preserved := cabi.2.2.2 i (by omega)
    have nine : i ≠ 9#5 := by intro eq; rw [eq] at bound; exact (by decide : ¬ 12 ≤ (9#5).toNat) bound
    have ten : i ≠ 10#5 := by intro eq; rw [eq] at bound; exact (by decide : ¬ 12 ≤ (10#5).toNat) bound
    have eleven : i ≠ 11#5 := by intro eq; rw [eq] at bound; exact (by decide : ¬ 12 ≤ (11#5).toNat) bound
    have x0 : i ≠ 0#5 := by intro eq; rw [eq] at bound; exact (by decide : ¬ 12 ≤ (0#5).toNat) bound
    have x1 : i ≠ 1#5 := by intro eq; rw [eq] at bound; exact (by decide : ¬ 12 ≤ (1#5).toNat) bound
    have x2 : i ≠ 2#5 := by intro eq; rw [eq] at bound; exact (by decide : ¬ 12 ≤ (2#5).toNat) bound
    simpa [final, restore, ready, args, calleeState, State.readReg64, State.writeReg64,
      State.setMem, State.setPC, RegFile.read, RegFile.write, fp, lr, nine, ten, eleven,
      x0, x1, x2] using preserved
  · have order : count s ≤ length s ∧ length s ≤ capacity := valid
    refine ⟨?_, ?_, afterLength e valid shadow⟩
    · simpa only [status, if_pos order] using code
    · simpa only [remaining, if_pos order] using
        (VarintLength.ARM64.read64_after_write64 mid.mem (state s) (update s))
  · have shadow := cabi.2.2.1
    unfold Copy.ARM64.Rest at shadow
    have fixed := congrArg (fun (m : State) => m.writeReg64 .sp s.sp) shadow
    simpa [ambient, final, restore, ready, args, State.setMem, State.setPC,
      State.writeReg64, State.setStatus, cabi.2.1, e.running, calleeState] using fixed
  · intro a
    change written.perm a = s.mem.perm a
    have same : (calleeState base s).mem.perm a = s.mem.perm a := congrFun (savedPerm s savedJob) a
    simpa only [written, Memory.write64, write8_perm] using (perm a).trans same
  · intro a notFrame notOut
    have notLength : ¬ Span (state s) 8 a := fun h => notOut ⟨valid, .inl h⟩
    have notPayload : ¬ Span (state s + 8#64) (length s-count s) a :=
      fun h => notOut ⟨valid,.inr h⟩
    have unchanged := MplexHeader.ARM64.Memory.write64_outside mid.mem (state s) (update s) a notLength
    exact (Agree.read8 unchanged).trans ((copyFrameRead valid shadow a notPayload).trans
      (savedOutside s savedJob a notFrame))

theorem rejectsResult {base : Addr} {s t : State} (e : Entry base s)
    (invalid : ¬ accepts (length s) (count s))
    (memory : t.mem = savedFrame s [0,1]) (code : t.readReg64 .x0 = 1) : Result s t := by
  obtain ⟨flag, extent, same⟩ := rejected (before := bytes s) invalid
  have agreed := savedAgree s [0,1] e.stateFrame
  refine ⟨by simpa only [flag] using code, ?_, ?_⟩
  · rw [extent, memory, length, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have part : Agree (savedFrame s [0,1]) s.mem (state s) 8 := by
      intro a hit
      obtain ⟨i, inside, addr⟩ := hit
      exact agreed a ⟨i, Nat.lt_of_lt_of_le inside (Nat.le_add_right _ _), addr⟩
    exact part.read64
  · intro i
    rw [same, memory]
    exact congrArg UInt8.ofBitVec (Agree.read8 (agreed _
      (subspan (offset := 8) (by omega) ⟨i.val, i.isLt, rfl⟩)))

theorem alwaysRetires {base : Addr} {s : State} (e : Entry base s) :
    ∃ t, Run base s t ∧ ABI s t ∧ Result s t ∧ ambient t = ambient s ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧
      (∀ a, ¬ Span (frame s) 96 a → ¬ StateWrite s a → t.mem.read8 a = s.mem.read8 a) := by
  by_cases valid : accepts (length s) (count s)
  · exact acceptance e valid
  · obtain ⟨t, run, abi, mem, code, clear⟩ := rejection e valid
    exact ⟨t, run, abi, rejectsResult e valid mem code, clear,
      (fun a => by rw [mem, savedPerm]),
      fun a outside _ => by rw [mem]; exact savedOutside s [0,1] a outside⟩

theorem resultSuffix {s t : State} (result : Result s t)
    (valid : accepts (length s) (count s)) :
    sequence (fun i => UInt8.ofBitVec (t.mem.read8 (state s + 8#64 + BitVec.ofNat 64 i)))
        (remaining (length s) (count s)) =
      (sequence (bytes s) (length s)).drop (count s) := by
  rw [← exact_suffix (bytes s) valid]
  unfold sequence
  apply List.map_congr_left
  intro i inside
  have lengthBound : remaining (length s) (count s) ≤ capacity := by
    rw [remaining, if_pos (show count s ≤ length s ∧ length s ≤ capacity from valid)]
    exact Nat.le_trans (Nat.sub_le _ _) valid.2
  exact result.2.2 ⟨i, Nat.lt_of_lt_of_le (List.mem_range.mp inside) lengthBound⟩

theorem referenceClaim : ReferenceClaim := by
  intro base s e
  obtain ⟨t, run, _, result, _, _, _⟩ := alwaysRetires e
  exact ⟨t, run, result, resultSuffix result⟩

theorem abiClaim : ABIClaim := by
  intro base s e
  obtain ⟨t, run, abi, _, _, _, _⟩ := alwaysRetires e
  exact ⟨t, run, abi⟩

theorem disclosureClaim : DisclosureClaim := by
  intro base s e
  obtain ⟨t, run, _, result, clear, _, _⟩ := alwaysRetires e
  exact ⟨t, run, result, clear⟩

theorem effectsClaim : EffectsClaim := by
  intro base s e
  obtain ⟨t, run, _, _, clear, _, _⟩ := alwaysRetires e
  exact ⟨t, run, (show (ambient t).trace = (ambient s).trace from congrArg State.trace clear), clear⟩

end Libp2p.OutDrop.ARM64
