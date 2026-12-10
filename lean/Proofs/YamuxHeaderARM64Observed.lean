import Proofs.YamuxHeaderARM64Schedule

namespace Libp2p.YamuxHeader.ARM64
open Arm64

def PrefixGrants (base : BitVec 64) (s : State) (n : Nat) : Prop :=
  ∀ k, k < n → accessGranted (executePrefix base s k)
    (instructions[k]?.getD (.ret .lr))

set_option linter.unusedSimpArgs false

/-- Each instruction preserves the output pointer and all write grants. -/
theorem output_access_preserved (base : BitVec 64) (s : State) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst) :
    ((program base).evalInst inst s).readReg64 .x4 = s.readReg64 .x4 ∧
    ∀ p n, ((program base).evalInst inst s).mem.canWrite p n = s.mem.canWrite p n := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [eval_load_type _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_load_flags _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_load_id _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_load_length _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_store_zero _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_store_type _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_reverse_flags]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_store_flags _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_reverse_id]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_store_id _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_reverse_length]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_store_length _ _ (by simpa [accessGranted, evalAddrMode] using grant)]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_status]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]
  · rw [eval_return]
    simp [State.writeReg64, State.writeReg, State.setMem, State.advancePC, State.setPC,
      State.readReg64, RegFile.read, RegFile.write, write8_canWrite, write16_canWrite, write32_canWrite]

/-- The remaining ten instructions need only the initial write grants. -/
theorem late_grant (s t : State) (k : Nat) (lo : 4 ≤ k) (hi : k < 14)
    (pointer : t.readReg64 .x4 = s.readReg64 .x4)
    (permissions : ∀ p n, t.mem.canWrite p n = s.mem.canWrite p n)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    accessGranted t (instructions[k]?.getD (.ret .lr)) := by
  have cases : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
      k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h <;> subst k
  all_goals simp [instructions, accessGranted, evalAddrMode, pointer, permissions, h0, h1, h2, h4, h8]
  all_goals first | exact h1 | exact h2 | exact h4 | exact h8

theorem late_stable {base : BitVec 64} {s : State}
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true)
    (n : Nat) (bound : n ≤ 10) :
    (executePrefix base s (4 + n)).readReg64 .x4 = s.readReg64 .x4 ∧
      ∀ p size, (executePrefix base s (4 + n)).mem.canWrite p size = s.mem.canWrite p size := by
  induction n with
  | zero =>
    obtain ⟨_, _, _, _, mem, _, _, pointer, _⟩ := loadInputs_effect base s r0 r1 r2 r3
    change (loadInputs base s).readReg64 .x4 = s.readReg64 .x4 ∧
      ∀ p size, (loadInputs base s).mem.canWrite p size = s.mem.canWrite p size
    exact ⟨pointer, by intro p size; rw [mem]⟩
  | succ n ih =>
    have prev := ih (by omega)
    have kbound : 4 + n < instructions.length := by simp [instructions]; omega
    have leaf : instructions[4+n]?.getD (.ret .lr) ∈ instructions := by
      rw [List.getElem?_eq_getElem kbound]
      exact List.getElem_mem kbound
    have grant := late_grant s (executePrefix base s (4+n)) (4+n) (by omega) (by omega)
      prev.1 prev.2 h0 h1 h2 h4 h8
    have stable := output_access_preserved base (executePrefix base s (4+n)) _ leaf grant
    rw [show 4 + (n+1) = (4+n)+1 by omega, executePrefix]
    exact ⟨stable.1.trans prev.1, fun p size => (stable.2 p size).trans (prev.2 p size)⟩

theorem prefix_grants {base : BitVec 64} {s : State}
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) : PrefixGrants base s 14 := by
  intro k hk
  by_cases early : k < 4
  · have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with h | h | h | h <;> subst k
    all_goals simp_all [accessGranted, executePrefix, instructions, Program.evalInst, execInstWithSvc,
      execLdr, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
      Memory.readSized, State.writeReg, State.writeReg64, State.advancePC, State.readReg64,
      RegFile.read, RegFile.write]
  · have stable := late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 (k-4) (by omega)
    have eq : 4 + (k-4) = k := by omega
    rw [eq] at stable
    exact late_grant s (executePrefix base s k) k (by omega) hk stable.1 stable.2 h0 h1 h2 h4 h8

theorem ObservedRetires.append {p : Program} {s t u : State} {a b : List Access}
    (left : ObservedRetires p a s t) (right : ObservedRetires p b t u) :
    ObservedRetires p (a ++ b) s u := by
  induction left with
  | done => exact right
  | next step rest ih => exact .next step (ih right)

theorem observed_prefix {base : BitVec 64} {s : State} {n : Nat}
    (bound : n ≤ words.length) (ready : PrefixReady base s n) (grants : PrefixGrants base s n) :
    ∃ events, ObservedRetires (program base) events s (executePrefix base s n) ∧ events.length = n := by
  induction n with
  | zero => exact ⟨[], .done _, rfl⟩
  | succ n ih =>
    have boundN : n < words.length := by omega
    have boundI : n < instructions.length := by simpa [words, instructions] using boundN
    have before : PrefixReady base s n := fun k hk => ready k (by omega)
    have grantsBefore : PrefixGrants base s n := fun k hk => grants k (by omega)
    obtain ⟨events, previous, count⟩ := ih (by omega) before grantsBefore
    obtain ⟨running, loaded, pc⟩ := ready n (by omega)
    have fetched := fetch_instruction loaded ⟨n, boundN⟩
    have leaf : instructions[n]?.getD (.ret .lr) ∈ instructions := by
      rw [List.getElem?_eq_getElem boundI]
      exact List.getElem_mem boundI
    have next : ObservedStep (program base) (executePrefix base s n)
        ((program base).evalInst (instructions[n]?.getD (.ret .lr)) (executePrefix base s n))
        (observe (executePrefix base s n) (instructions[n]?.getD (.ret .lr))) := by
      apply ObservedStep.exec running _ leaf (grants n (by omega))
      simpa only [pc, List.getElem?_eq_getElem boundI, Option.getD_some] using fetched
    refine ⟨events ++ [observe (executePrefix base s n) (instructions[n]?.getD (.ret .lr))], ?_, ?_⟩
    · exact previous.append (.next next (.done _))
    · simp [count]

theorem invocation_observed {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true)
    (apart : ∀ i, i < 12 → ∀ j, j < 56 →
      s.readReg64 .x4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    ∃ events, ObservedRetires (program base) events s (executeCall base s) ∧ events.length = 14 := by
  have a0 : ∀ j, j < 56 → s.readReg64 .x4 ≠ base + BitVec.ofNat 64 j := by
    simpa using apart 0 (by omega)
  have a1 : ∀ j, j < 56 → s.readReg64 .x4 + 1 ≠ base + BitVec.ofNat 64 j := by
    simpa using apart 1 (by omega)
  have a2 : ∀ i, i < 2 → ∀ j, j < 56 → s.readReg64 .x4 + 2 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (2 + i) (by omega) j hj
  have a4 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (4 + i) (by omega) j hj
  have a8 : ∀ i, i < 4 → ∀ j, j < 56 → s.readReg64 .x4 + 8 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j := by
    intro i hi j hj
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using apart (8 + i) (by omega) j hj
  rw [← executePrefix_complete]
  exact observed_prefix (by decide)
    (status_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 a8 a4 a2 a0 a1)
    (prefix_grants r0 r1 r2 r3 h0 h1 h2 h4 h8)


theorem invocation_peer_schedule {base : BitVec 64} {s : State}
    (running : s.status = .Running) (loaded : HasImage base s.mem) (pc : s.pc = base)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true)
    (apart : ∀ i, i < 12 → ∀ j, j < 56 →
      s.readReg64 .x4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j) :
    ∃ events, events.length = 14 ∧ ∀ slots : List (List (BitVec 64 × BitVec 8)),
      slots.length = events.length + 1 →
      (∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4,
        event.1 + BitVec.ofNat 64 j.val ≠ w.1) →
      (∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) →
        ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) →
      Interleaves (program base) events s (applyStateWrites (executeCall base s) slots.flatten) := by
  obtain ⟨events, run, count⟩ := invocation_observed running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 apart
  refine ⟨events, count, ?_⟩
  intro slots size code data
  exact retires_schedule run slots size code data

/-- The observation list is fixed by the actual intermediate CPU states. -/
def prefixTrace (base : BitVec 64) (s : State) : Nat → List Access
  | 0 => []
  | n + 1 => prefixTrace base s n ++
      [observe (executePrefix base s n) (instructions[n]?.getD (.ret .lr))]

theorem prefixTrace_length (base : BitVec 64) (s : State) (n : Nat) :
    (prefixTrace base s n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixTrace, ih]

theorem observed_prefix_trace {base : BitVec 64} {s : State} {n : Nat}
    (bound : n ≤ words.length) (ready : PrefixReady base s n) (grants : PrefixGrants base s n) :
    ObservedRetires (program base) (prefixTrace base s n) s (executePrefix base s n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have boundN : n < words.length := by omega
    have boundI : n < instructions.length := by simpa [words, instructions] using boundN
    have before : PrefixReady base s n := fun k hk => ready k (by omega)
    have grantsBefore : PrefixGrants base s n := fun k hk => grants k (by omega)
    have previous := ih (by omega) before grantsBefore
    obtain ⟨running, loaded, pc⟩ := ready n (by omega)
    have fetched := fetch_instruction loaded ⟨n, boundN⟩
    have leaf : instructions[n]?.getD (.ret .lr) ∈ instructions := by
      rw [List.getElem?_eq_getElem boundI]
      exact List.getElem_mem boundI
    have next : ObservedStep (program base) (executePrefix base s n)
        ((program base).evalInst (instructions[n]?.getD (.ret .lr)) (executePrefix base s n))
        (observe (executePrefix base s n) (instructions[n]?.getD (.ret .lr))) := by
      apply ObservedStep.exec running _ leaf (grants n (by omega))
      simpa only [pc, List.getElem?_eq_getElem boundI, Option.getD_some] using fetched
    exact previous.append (.next next (.done _))

end Libp2p.YamuxHeader.ARM64
