import Requirements.VarintPutARM64

namespace Libp2p.VarintPut.ARM64
open Arm64

private theorem byteAddress {p : BitVec 64} {i j : Nat} (hi : i < 24) (hj : j < 24) (h : i ≠ j) :
    p + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
  intro same
  have he := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp same)
  simp only [BitVec.toNat_ofNat] at he
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)] at he
  exact h he

private theorem cells_write64_outside (m : Memory) (p v a : BitVec 64)
    (outside : ¬ InBuffer p 8 a) : (m.write64 p v).cells a = m.cells a := by
  have apart (i : Fin 8) : a ≠ p + BitVec.ofNat 64 i.val :=
    fun hit => outside ⟨i.val, i.isLt, hit⟩
  have a0 : a ≠ p := by simpa using apart 0
  have a1 : a ≠ p + 1#64 := apart 1
  have a2 : a ≠ p + 2#64 := apart 2
  have a3 : a ≠ p + 3#64 := apart 3
  have a4 : a ≠ p + 4#64 := apart 4
  have a5 : a ≠ p + 5#64 := apart 5
  have a6 : a ≠ p + 6#64 := apart 6
  have a7 : a ≠ p + 7#64 := apart 7
  simp [Memory.write64, Memory.write8, a0, a1, a2, a3, a4, a5, a6, a7]

private theorem read8_write64_inside (m : Memory) (p v : BitVec 64) (i : Nat) (hi : i < 8) :
    (m.write64 p v).read8 (p + BitVec.ofNat 64 i) = (v >>> (8 * i)).setWidth 8 := by
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.add_right_inj, BitVec.extractLsb'] <;>
    apply BitVec.eq_of_toNat_eq <;> simp

private theorem buffer_shift (p : BitVec 64) (n : Nat) (i : Nat) :
    p + BitVec.ofNat 64 (n + i) = p + BitVec.ofNat 64 n + BitVec.ofNat 64 i := by
  simp only [BitVec.ofNat_add, BitVec.add_assoc]

private theorem cells_writeBytes_outside (m : Memory) (p a : BitVec 64) (bs : List (BitVec 8))
    (outside : ¬ InBuffer p bs.length a) : (m.writeBytes p bs).cells a = m.cells a := by
  induction bs generalizing m p with
  | nil => rfl
  | cons b bs ih =>
    have head : a ≠ p := fun hit => outside ⟨0, by simp, by simpa using hit⟩
    have tail : ¬ InBuffer (p + 1#64) bs.length a := by
      rintro ⟨i, hi, eq⟩
      exact outside ⟨1 + i, by simp; omega, eq.trans (buffer_shift p 1 i).symm⟩
    simp only [Memory.writeBytes, ih _ _ tail, Memory.write8, if_neg head]

private theorem read8_writeBytes_inside (m : Memory) (p : BitVec 64) (bs : List (BitVec 8))
    (bound : bs.length ≤ 16) (i : Nat) (hi : i < bs.length) :
    (m.writeBytes p bs).read8 (p + BitVec.ofNat 64 i) = bs[i] := by
  induction bs generalizing m p i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [BitVec.add_zero, List.getElem_cons_zero, Memory.writeBytes]
      have tail : ¬ InBuffer (p + 1#64) bs.length p := by
        rintro ⟨i, hi, eq⟩
        apply byteAddress (p := p) (i := 0) (j := 1 + i) (by omega) (by simp at bound; omega) (by omega)
        simpa [buffer_shift] using eq
      simp [Memory.read8, cells_writeBytes_outside _ _ _ _ tail, Memory.write8]
    | succ i =>
      have success := ih (m.write8 p b) (p + 1#64) (by simp at bound; omega) i (by simpa using hi)
      simp only [List.getElem_cons_succ, Memory.writeBytes]
      rw [show i + 1 = 1 + i by omega, buffer_shift]
      exact success

private theorem output_length_bound (s : State) : (bytes s).length ≤ 10 := by
  simpa [bytes] using Libp2p.VarintPut.reference_length_le (value s)

private theorem resultMemory_frame (s : State) (a : BitVec 64)
    (outside : ¬ InBuffer (s.readReg64 .x1) 24 a) : (resultMemory s).cells a = s.mem.cells a := by
  let p := s.readReg64 .x1
  have first : ¬ InBuffer p 8 a := by
    rintro ⟨i, hi, eq⟩
    exact outside ⟨i, by omega, eq⟩
  have payload : ¬ InBuffer (p + 8#64) 8 a := by
    rintro ⟨i, hi, eq⟩
    exact outside ⟨8 + i, by omega, eq.trans (buffer_shift p 8 i).symm⟩
  have tail : ¬ InBuffer (p + 8#64 + 8#64) 8 a := by
    rintro ⟨i, hi, eq⟩
    have eq' : p + 8#64 + 8#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    rw [eq'] at eq
    exact outside ⟨16 + i, by omega, eq.trans (buffer_shift p 16 i).symm⟩
  have data : ¬ InBuffer (p + 8#64) (bytes s).length a := by
    rintro ⟨i, hi, eq⟩
    have bound := output_length_bound s
    exact outside ⟨8 + i, by omega, eq.trans (buffer_shift p 8 i).symm⟩
  let cleared := (s.mem.write64 (p + 8#64) 0).write64 (p + 8#64 + 8#64) 0
  change ((cleared.writeBytes (p + 8#64) (bytes s)).write64 p _).cells a = _
  unfold cleared
  rw [cells_write64_outside _ _ _ _ first, cells_writeBytes_outside _ _ _ _ data,
      cells_write64_outside _ _ _ _ tail, cells_write64_outside _ _ _ _ payload]

private theorem read8_congr_cells {m n : Memory} {a : BitVec 64} (h : m.cells a = n.cells a) :
    m.read8 a = n.read8 a := by simp only [Memory.read8, h]

private theorem resultMemory_output (s : State) : Output s (resultMemory s) := by
  constructor
  · intro i hi
    exact read8_write64_inside _ _ _ i hi
  · intro i hi
    let p := s.readReg64 .x1
    let clear := (s.mem.write64 (p + 8#64) 0).write64 (p + 8#64 + 8#64) 0
    have first : ¬ InBuffer p 8 (p + 8#64 + BitVec.ofNat 64 i) := by
      rintro ⟨j, hj, eq⟩
      exact byteAddress (p := p) (i := 8 + i) (j := j) (by omega) (by omega) (by omega)
        ((buffer_shift p 8 i).trans eq)
    change ((clear.writeBytes (p + 8#64) (bytes s)).write64 p _).read8 _ = payloadByte s i
    rw [read8_congr_cells (cells_write64_outside _ _ _ _ first)]
    by_cases encoded : i < (bytes s).length
    · have bound := output_length_bound s
      rw [read8_writeBytes_inside _ _ _ (by omega) i encoded]
      simp [payloadByte, List.getElem?_eq_getElem encoded]
    · have noData : ¬ InBuffer (p + 8#64) (bytes s).length (p + 8#64 + BitVec.ofNat 64 i) := by
        rintro ⟨j, hj, eq⟩
        have bound := output_length_bound s
        exact byteAddress (p := p + 8#64) (i := i) (j := j) (by omega) (by omega) (by omega) eq
      rw [read8_congr_cells (cells_writeBytes_outside _ _ _ _ noData)]
      simp only [payloadByte, List.getElem?_eq_none (by omega : (bytes s).length ≤ i), Option.getD_none]
      by_cases firstHalf : i < 8
      · have noTail : ¬ InBuffer (p + 8#64 + 8#64) 8 (p + 8#64 + BitVec.ofNat 64 i) := by
          rintro ⟨j, hj, eq⟩
          exact byteAddress (p := p + 8#64) (i := i) (j := 8 + j) (by omega) (by omega) (by omega)
            (eq.trans (buffer_shift (p + 8#64) 8 j).symm)
        rw [show clear = (s.mem.write64 (p + 8#64) 0).write64 (p + 8#64 + 8#64) 0 from rfl]
        rw [read8_congr_cells (cells_write64_outside _ _ _ _ noTail)]
        simpa using read8_write64_inside s.mem (p + 8#64) 0 i firstHalf
      · have eq := buffer_shift (p + 8#64) 8 (i - 8)
        have index : 8 + (i - 8) = i := by omega
        rw [index] at eq
        rw [eq]
        exact (read8_write64_inside _ _ 0 (i - 8) (by omega)).trans (by simp)

private theorem callFacts (base : BitVec 64) (s : State) (entry : Entry base s) :
    let final := executeLoop base 9 (enter base s)
    Run base s final ∧ (trace base s).length ≤ 65 ∧ final.mem = resultMemory s ∧
    final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧ final.sp = s.sp ∧ final.status = s.status ∧
    TraceFootprint base (fun a => InBuffer (s.readReg64 .x0) 8 a ∨ InBuffer (s.readReg64 .x1) 24 a)
      (trace base s) := by
  obtain ⟨events, bound, run, memory, status, ret, sp, running, footprint, events_eq⟩ :=
    actual_observed_reference base s entry.loaded entry.running entry.pc entry.readable entry.writeFirst
      entry.writeSecond entry.byteWritable entry.lengthWritable entry.codeSeparate
  subst events
  exact ⟨run, bound, memory, status, ret, sp, running, footprint⟩

private theorem output_at (s : State) (m n : Memory) (eq : ∀ i, i < 24 →
    m.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i) = n.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i))
    (out : Output s n) : Output s m := by
  refine ⟨fun i hi => (eq i (by omega)).trans (out.1 i hi), ?_⟩
  intro i hi
  have h := eq (8 + i) (by omega)
  rw [buffer_shift] at h
  exact h.trans (out.2 i hi)

private theorem scheduledFacts (base : BitVec 64) (s : State) (entry : Entry base s) :
    let final := executeLoop base 9 (enter base s)
    ∀ slots : List (List (BitVec 64 × BitVec 8)), slots.length = (trace base s).length →
      (∀ w ∈ slots.flatten, ¬ InBuffer base 60 w.1 ∧
        ¬ InBuffer (s.readReg64 .x0) 8 w.1 ∧ ¬ InBuffer (s.readReg64 .x1) 24 w.1) →
      let scheduled := applyStateWrites final slots.flatten
      FirstReturnSchedule (program base) (s.readReg64 .lr) (trace base s) s scheduled ∧
      scheduled.readReg64 .x0 = 0 ∧ Output s scheduled.mem ∧
      ∀ r, Reg.x0 ≠ r → Reg.x2 ≠ r → Reg.x3 ≠ r → scheduled.readReg64 r = s.readReg64 r := by
  obtain ⟨events, _, _, events_eq, schedules⟩ :=
    actual_first_return_output base s entry.loaded entry.running entry.pc entry.readable entry.writeFirst
      entry.writeSecond entry.byteWritable entry.lengthWritable entry.codeSeparate entry.returnOutside
  subst events
  dsimp only
  intro slots size allowed
  obtain ⟨run, status, _, _, _, registers, bytes_eq⟩ := schedules slots size allowed
  exact ⟨run, status, output_at _ _ _ bytes_eq (resultMemory_output s), registers⟩

private theorem referenceClaim : ReferenceClaim := by
  intro base s entry
  obtain ⟨run, _, mem, status, _⟩ := callFacts base s entry
  exact ⟨_, run, status, mem ▸ resultMemory_output s⟩

private theorem abiClaim : ABIClaim := by
  intro base s entry
  obtain ⟨run, _, _, _, ret, sp, running, _⟩ := callFacts base s entry
  let slots : List (List (BitVec 64 × BitVec 8)) := List.replicate (trace base s).length []
  have noWrites : slots.flatten = [] := by simp [slots]
  obtain ⟨_, _, _, registers⟩ := scheduledFacts base s entry slots (by simp [slots]) (by simp [noWrites])
  have vectors := congrArg State.vregs run.preserves_ambient
  exact ⟨_, run, sp, ret, running, vectors, by simpa [noWrites, applyStateWrites] using registers⟩

private theorem memoryClaim : MemoryClaim := by
  intro base s entry
  obtain ⟨run, _, mem, _, _, _, _, footprint⟩ := callFacts base s entry
  exact ⟨_, run, footprint, mem, fun a outside => by rw [mem]; exact resultMemory_frame s a outside⟩

private theorem terminationClaim : TerminationClaim := by
  intro base s entry
  obtain ⟨run, bound, _, _, ret, _, _, footprint⟩ := callFacts base s entry
  refine ⟨_, run, bound, run.toRuns, fun _ other => other.deterministic run.toRuns, ret, ?_⟩
  intro event member hit
  obtain ⟨i, hi, atPC⟩ := (footprint event member).1
  exact entry.returnOutside ⟨i, by omega, hit.symm.trans atPC⟩

private theorem concurrencyClaim : ConcurrencyClaim := by
  intro base s entry slots size allowed
  obtain ⟨run, status, out, _⟩ := scheduledFacts base s entry slots size allowed
  exact ⟨_, run, status, out⟩

private theorem publicTraceClaim : PublicTraceClaim := by
  intro base s t es et input out v
  obtain ⟨sf, rs, _, os⟩ := referenceClaim base s es
  obtain ⟨tf, rt, _, ot⟩ := referenceClaim base t et
  refine ⟨sf, tf, rs, rt, by unfold trace; rw [input, out, v], ?_⟩
  intro i hi
  have sameBytes : bytes s = bytes t := by unfold bytes; rw [v]
  by_cases length : i < 8
  · rw [os.1 i length, ot.1 i length, sameBytes]
  · have payload : i - 8 < 16 := by omega
    have shift : 8 + (i - 8) = i := by omega
    have left := buffer_shift (s.readReg64 .x1) 8 (i - 8)
    have right := buffer_shift (t.readReg64 .x1) 8 (i - 8)
    rw [shift] at left right
    rw [left, right, os.2 (i - 8) payload, ot.2 (i - 8) payload]
    unfold payloadByte
    rw [sameBytes]

private theorem ambientClaim : AmbientClaim := by
  intro base s entry
  obtain ⟨run, _⟩ := callFacts base s entry
  exact ⟨_, run, run.preserves_ambient⟩

private theorem timingClaim : TimingClaim := by
  refine ⟨by decide, by decide, ?_⟩
  intro base s entry
  obtain ⟨run, bound, _⟩ := callFacts base s entry
  exact ⟨_, run, bound⟩

private theorem disclosureClaim : DisclosureClaim := by
  intro base s entry
  obtain ⟨run, _, mem, _⟩ := callFacts base s entry
  exact ⟨_, run, mem ▸ resultMemory_output s, run.preserves_ambient,
    fun a outside => by rw [mem]; exact resultMemory_frame s a outside⟩

/-- The complete ARM64 baseline, instantiated at the pinned writer requirements. -/
theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨referenceClaim, abiClaim, memoryClaim, terminationClaim, concurrencyClaim,
    publicTraceClaim, disclosureClaim, timingClaim, ambientClaim⟩

end Libp2p.VarintPut.ARM64
