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

theorem invocation_trace {base : BitVec 64} {s : State}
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
    ObservedRetires (program base) (prefixTrace base s 14) s (executeCall base s) := by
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
  exact observed_prefix_trace (by decide)
    (status_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 a8 a4 a2 a0 a1)
    (prefix_grants r0 r1 r2 r3 h0 h1 h2 h4 h8)



/-- Public code and buffer addresses determine the complete observation trace. -/
def callTrace (base : BitVec 64) (s : State) : List Access :=
  [(base + 0, some (s.readReg64 .x0, 8)), (base + 4, some (s.readReg64 .x1, 8)),
   (base + 8, some (s.readReg64 .x2, 8)), (base + 12, some (s.readReg64 .x3, 8)),
   (base + 16, some (s.readReg64 .x4, 1)), (base + 20, some (s.readReg64 .x4 + 1, 1)),
   (base + 24, none), (base + 28, some (s.readReg64 .x4 + 2, 2)), (base + 32, none),
   (base + 36, some (s.readReg64 .x4 + 4, 4)), (base + 40, none),
   (base + 44, some (s.readReg64 .x4 + 8, 4)), (base + 48, none), (base + 52, none)]

set_option maxHeartbeats 2000000 in
theorem trace_eq {base : BitVec 64} {s : State} (ready : PrefixReady base s 14)
    (r0 : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (r1 : s.mem.canRead (s.readReg64 .x1) 8 = true)
    (r2 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (r3 : s.mem.canRead (s.readReg64 .x3) 8 = true)
    (h0 : s.mem.canWrite (s.readReg64 .x4) 1 = true)
    (h1 : s.mem.canWrite (s.readReg64 .x4 + 1) 1 = true)
    (h2 : s.mem.canWrite (s.readReg64 .x4 + 2) 2 = true)
    (h4 : s.mem.canWrite (s.readReg64 .x4 + 4) 4 = true)
    (h8 : s.mem.canWrite (s.readReg64 .x4 + 8) 4 = true) :
    prefixTrace base s 14 = callTrace base s := by
  have pc0 := (ready 0 (by decide)).2.2
  have e0 : observe (executePrefix base s 0) (instructions[0]?.getD (.ret .lr)) =
      (base + 0, some (s.readReg64 .x0, 8)) := by
    simp [observe, instructions, evalAddrMode, pc0]
    all_goals simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.writeReg, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]
  have pc1 := (ready 1 (by decide)).2.2
  have e1 : observe (executePrefix base s 1) (instructions[1]?.getD (.ret .lr)) =
      (base + 4, some (s.readReg64 .x1, 8)) := by
    simp [observe, instructions, evalAddrMode, pc1]
    all_goals simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.writeReg, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]
  have pc2 := (ready 2 (by decide)).2.2
  have e2 : observe (executePrefix base s 2) (instructions[2]?.getD (.ret .lr)) =
      (base + 8, some (s.readReg64 .x2, 8)) := by
    simp [observe, instructions, evalAddrMode, pc2]
    all_goals simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.writeReg, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]
  have pc3 := (ready 3 (by decide)).2.2
  have e3 : observe (executePrefix base s 3) (instructions[3]?.getD (.ret .lr)) =
      (base + 12, some (s.readReg64 .x3, 8)) := by
    simp [observe, instructions, evalAddrMode, pc3]
    all_goals simp_all [executePrefix, instructions, Program.evalInst, execInstWithSvc, execLdr,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
      State.writeReg, State.writeReg64, State.advancePC, State.readReg64, RegFile.read, RegFile.write]
  have pc4 := (ready 4 (by decide)).2.2
  have pointer4 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 0 (by decide)).1
  have e4 : observe (executePrefix base s 4) (instructions[4]?.getD (.ret .lr)) =
      (base + 16, some (s.readReg64 .x4, 1)) := by
    simp [observe, instructions, evalAddrMode, pc4, pointer4]
  have pc5 := (ready 5 (by decide)).2.2
  have pointer5 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 1 (by decide)).1
  have e5 : observe (executePrefix base s 5) (instructions[5]?.getD (.ret .lr)) =
      (base + 20, some (s.readReg64 .x4 + 1, 1)) := by
    simp [observe, instructions, evalAddrMode, pc5, pointer5]
  have pc6 := (ready 6 (by decide)).2.2
  have pointer6 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 2 (by decide)).1
  have e6 : observe (executePrefix base s 6) (instructions[6]?.getD (.ret .lr)) =
      (base + 24, none) := by
    simp [observe, instructions, evalAddrMode, pc6, pointer6]
  have pc7 := (ready 7 (by decide)).2.2
  have pointer7 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 3 (by decide)).1
  have e7 : observe (executePrefix base s 7) (instructions[7]?.getD (.ret .lr)) =
      (base + 28, some (s.readReg64 .x4 + 2, 2)) := by
    simp [observe, instructions, evalAddrMode, pc7, pointer7]
  have pc8 := (ready 8 (by decide)).2.2
  have pointer8 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 4 (by decide)).1
  have e8 : observe (executePrefix base s 8) (instructions[8]?.getD (.ret .lr)) =
      (base + 32, none) := by
    simp [observe, instructions, evalAddrMode, pc8, pointer8]
  have pc9 := (ready 9 (by decide)).2.2
  have pointer9 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 5 (by decide)).1
  have e9 : observe (executePrefix base s 9) (instructions[9]?.getD (.ret .lr)) =
      (base + 36, some (s.readReg64 .x4 + 4, 4)) := by
    simp [observe, instructions, evalAddrMode, pc9, pointer9]
  have pc10 := (ready 10 (by decide)).2.2
  have pointer10 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 6 (by decide)).1
  have e10 : observe (executePrefix base s 10) (instructions[10]?.getD (.ret .lr)) =
      (base + 40, none) := by
    simp [observe, instructions, evalAddrMode, pc10, pointer10]
  have pc11 := (ready 11 (by decide)).2.2
  have pointer11 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 7 (by decide)).1
  have e11 : observe (executePrefix base s 11) (instructions[11]?.getD (.ret .lr)) =
      (base + 44, some (s.readReg64 .x4 + 8, 4)) := by
    simp [observe, instructions, evalAddrMode, pc11, pointer11]
  have pc12 := (ready 12 (by decide)).2.2
  have pointer12 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 8 (by decide)).1
  have e12 : observe (executePrefix base s 12) (instructions[12]?.getD (.ret .lr)) =
      (base + 48, none) := by
    simp [observe, instructions, evalAddrMode, pc12, pointer12]
  have pc13 := (ready 13 (by decide)).2.2
  have pointer13 := (late_stable (base := base) r0 r1 r2 r3 h0 h1 h2 h4 h8 9 (by decide)).1
  have e13 : observe (executePrefix base s 13) (instructions[13]?.getD (.ret .lr)) =
      (base + 52, none) := by
    simp [observe, instructions, evalAddrMode, pc13, pointer13]
  simp only [prefixTrace, callTrace, List.nil_append, List.cons_append, List.append_nil, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13]

theorem invocation_call_trace {base : BitVec 64} {s : State}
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
    ObservedRetires (program base) (callTrace base s) s (executeCall base s) := by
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
  have ready := status_ready running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 a8 a4 a2 a0 a1
  rw [← trace_eq ready r0 r1 r2 r3 h0 h1 h2 h4 h8]
  exact invocation_trace running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 apart




theorem callTrace_code_disjoint (base a : BitVec 64) (s : State)
    (code : ∀ j, j < 56 → base + BitVec.ofNat 64 j ≠ a) :
    ∀ event ∈ callTrace base s, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a := by
  intro event member j
  simp only [callTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have separate := code (0 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (4 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (8 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (12 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (16 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (20 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (24 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (28 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (32 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (36 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (40 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (44 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (48 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · have separate := code (52 + j.val) (by have := j.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate

theorem callTrace_data_disjoint (base a : BitVec 64) (s : State)
    (input : ∀ reg ∈ [.x0, .x1, .x2, .x3], ∀ i, i < 8 → s.readReg64 reg + BitVec.ofNat 64 i ≠ a)
    (output : ∀ i, i < 12 → s.readReg64 .x4 + BitVec.ofNat 64 i ≠ a) :
    ∀ event ∈ callTrace base s, ∀ p n, event.2 = some (p, n) →
      ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a := by
  intro event member p n matched i
  simp only [callTrace, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    exact input .x0 (by simp) i.val i.isLt
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    exact input .x1 (by simp) i.val i.isLt
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    exact input .x2 (by simp) i.val i.isLt
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    exact input .x3 (by simp) i.val i.isLt
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    have separate := output (0 + i.val) (by have := i.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    have separate := output (1 + i.val) (by have := i.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · cases matched
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    have separate := output (2 + i.val) (by have := i.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · cases matched
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    have separate := output (4 + i.val) (by have := i.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · cases matched
  · simp only [Option.some.injEq, Prod.mk.injEq] at matched
    obtain ⟨rfl, rfl⟩ := matched
    have separate := output (8 + i.val) (by have := i.isLt; omega)
    simpa [BitVec.add_assoc, ← BitVec.ofNat_add] using separate
  · cases matched
  · cases matched

/-- A finite peer schedule outside a byte leaves that byte unchanged. -/
theorem applyStateWrites_preserve_cell (s : State) (writes : List (BitVec 64 × BitVec 8))
    (address : BitVec 64) (apart : ∀ w ∈ writes, address ≠ w.1) :
    (applyStateWrites s writes).mem.cells address = s.mem.cells address := by
  induction writes generalizing s with
  | nil => rfl
  | cons w tail ih =>
    change (applyStateWrites (patchState s w.1 w.2) tail).mem.cells address = _
    rw [ih (patchState s w.1 w.2) (fun z member => apart z (by simp [member]))]
    simp [patchState, Libp2p.VarintLength.ARM64.patchState, State.setMem, Memory.write8, apart w (by simp)]

theorem invocation_disjoint_schedule {base : BitVec 64} {s : State}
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
      s.readReg64 .x4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = 15)
    (code : ∀ w ∈ slots.flatten, ∀ i, i < 56 → base + BitVec.ofNat 64 i ≠ w.1)
    (input : ∀ w ∈ slots.flatten, ∀ reg ∈ [.x0, .x1, .x2, .x3], ∀ i, i < 8 →
      s.readReg64 reg + BitVec.ofNat 64 i ≠ w.1)
    (output : ∀ w ∈ slots.flatten, ∀ i, i < 12 → s.readReg64 .x4 + BitVec.ofNat 64 i ≠ w.1) :
    ∃ t, Interleaves (program base) (callTrace base s) s t ∧
      t = applyStateWrites (executeCall base s) slots.flatten ∧
      ∀ i, i < 12 → t.mem.cells (s.readReg64 .x4 + BitVec.ofNat 64 i) =
        (executeCall base s).mem.cells (s.readReg64 .x4 + BitVec.ofNat 64 i) := by
  let final := applyStateWrites (executeCall base s) slots.flatten
  have run := invocation_call_trace running loaded pc r0 r1 r2 r3 h0 h1 h2 h4 h8 apart
  refine ⟨final, ?_, rfl, ?_⟩
  · apply retires_schedule run slots
    · simpa [callTrace] using size
    · intro w member
      exact callTrace_code_disjoint base w.1 s (code w member)
    · intro w member
      exact callTrace_data_disjoint base w.1 s (input w member) (output w member)
  · intro i hi
    exact applyStateWrites_preserve_cell _ _ _ (fun w member => output w member i hi)

/-- The observed control/data-address trace is independent of all input words. -/
theorem callTrace_public (base : BitVec 64) (s t : State)
    (p0 : s.readReg64 .x0 = t.readReg64 .x0) (p1 : s.readReg64 .x1 = t.readReg64 .x1)
    (p2 : s.readReg64 .x2 = t.readReg64 .x2) (p3 : s.readReg64 .x3 = t.readReg64 .x3)
    (p4 : s.readReg64 .x4 = t.readReg64 .x4) : callTrace base s = callTrace base t := by
  simp [callTrace, p0, p1, p2, p3, p4]

/-- Explicit timing-model allowlist; no latency claim is made outside this model. -/
def timingSafe : Instr → Bool
  | .ldr .W64 .X64 false _ (.Offset _ _) => true
  | .str .B8 _ (.Offset _ _) | .str .H16 _ (.Offset _ _) | .str .W32 _ (.Offset _ _) => true
  | .dataProc1 .W32 .REV16 _ _ | .dataProc1 .W32 .REV _ _ => true
  | .moveWide .W64 .MOVZ _ _ _ | .ret _ => true
  | _ => false

theorem instructions_timingSafe : instructions.all timingSafe = true := by decide +kernel

/-- Each observed retirement is a real step of the pinned ISA model. -/
theorem ObservedRetires.toStepsN {p : Program} {s t : State} {events : List Access}
    (run : ObservedRetires p events s t) :
    Libp2p.VarintLength.ARM64.StepsN p events.length s t := by
  induction run with
  | done => exact .refl _
  | next step rest ih =>
    cases step with
    | exec running fetched _ _ => exact .step (.exec running fetched) ih

/-- Peer byte writes change memory only; the CPU state remains intact. -/
theorem applyStateWrites_control (s : State) (writes : List (BitVec 64 × BitVec 8)) :
    (applyStateWrites s writes).regs = s.regs ∧ (applyStateWrites s writes).pc = s.pc ∧
    (applyStateWrites s writes).sp = s.sp ∧ (applyStateWrites s writes).status = s.status ∧
    (applyStateWrites s writes).pstate = s.pstate ∧ (applyStateWrites s writes).trace = s.trace := by
  induction writes generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | cons w tail ih =>
    change (applyStateWrites (patchState s w.1 w.2) tail).regs = _ ∧ _
    exact ih (patchState s w.1 w.2)

theorem invocation_concurrent_refines {base : BitVec 64} {s : State}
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
      s.readReg64 .x4 + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = 15)
    (code : ∀ w ∈ slots.flatten, ∀ i, i < 56 → base + BitVec.ofNat 64 i ≠ w.1)
    (input : ∀ w ∈ slots.flatten, ∀ reg ∈ [.x0, .x1, .x2, .x3], ∀ i, i < 8 →
      s.readReg64 reg + BitVec.ofNat 64 i ≠ w.1)
    (output : ∀ w ∈ slots.flatten, ∀ i, i < 12 → s.readReg64 .x4 + BitVec.ofNat 64 i ≠ w.1) :
    ∃ t, Interleaves (program base) (callTrace base s) s t ∧
      t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧
      ∀ i, i < 12 → t.mem.cells (s.readReg64 .x4 + BitVec.ofNat 64 i) =
        (s.mem.writeBytes (s.readReg64 .x4)
          ((fromWords (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
            (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x1)))
            (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x2)))
            (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x3)))).map UInt8.toBitVec)).cells
              (s.readReg64 .x4 + BitVec.ofNat 64 i) := by
  obtain ⟨t, run, final, cells⟩ := invocation_disjoint_schedule running loaded pc r0 r1 r2 r3
    h0 h1 h2 h4 h8 apart slots size code input output
  have control := applyStateWrites_control (executeCall base s) slots.flatten
  rw [← final] at control
  obtain ⟨status, finalPC, stack, runningStatus, memory⟩ :=
    executeCall_refines base s r0 r1 r2 r3 h0 h1 h2 h4 h8
  have x0 : t.readReg64 .x0 = (executeCall base s).readReg64 .x0 := by
    change t.regs.read 0#5 = (executeCall base s).regs.read 0#5
    rw [control.1]
  refine ⟨t, run, x0.trans status, control.2.1.trans finalPC,
    control.2.2.1.trans stack, control.2.2.2.1.trans runningStatus, ?_⟩
  intro i hi
  rw [cells i hi, memory]

end Libp2p.YamuxHeader.ARM64
