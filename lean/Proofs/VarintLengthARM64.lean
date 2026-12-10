import Models.VarintLengthARM64
import Proofs.VarintLength
import Std.Tactic.BVDecide

namespace Libp2p.VarintLength.ARM64

open Arm64

/-- Fetching any resident instruction decodes the corresponding linked word. -/
theorem fetch_instruction {base : BitVec 64} {memory : Memory}
    (loaded : ImageLoaded base memory) (i : Fin 10) :
    (program base).fetchMem memory (base + BitVec.ofNat 64 (4 * i.val)) =
      some (instructions[i.val]'(by exact i.isLt)) := by
  obtain ⟨aligned, executable, word⟩ := loaded i
  have decodes : decode words[i.val] = some (instructions[i.val]'(by exact i.isLt)) := by
    have atSite := congrArg (fun list : List (Option Instr) => list[i.val]?) image_decode
    dsimp only at atSite
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem i.isLt,
      List.getElem?_eq_getElem (show i.val < instructions.length from i.isLt)] at atSite
    exact Option.some.inj atSite
  unfold Program.fetchMem
  change (if false then none else if _ then none else if !_ then none else _) = _
  simp only [Bool.false_eq_true, if_false, aligned, executable, Bool.not_true, word,
    ne_eq, not_true_eq_false]
  rw [getElem!_pos words i.val i.isLt]
  exact decodes

/-- One loaded instruction really retires under the pinned small-step semantics. -/
theorem step_instruction {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (i : Fin 10) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val)) :
    Step (program base) s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s) := by
  apply Step.exec running
  rw [pc]
  exact fetch_instruction loaded i

theorem observed_instruction {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (i : Fin 10) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (grant : accessGranted s (instructions[i.val]'(by exact i.isLt))) :
    ObservedStep (program base) s ((program base).evalInst (instructions[i.val]'(by exact i.isLt)) s)
      (observe s (instructions[i.val]'(by exact i.isLt))) := by
  apply ObservedStep.exec running
  · rw [pc]
    exact fetch_instruction loaded i
  · exact List.getElem_mem (by exact i.isLt)
  · exact grant

theorem Retires.trans {p : Program} {a b c : State} {x y : List Access}
    (first : Retires p x a b) (second : Retires p y b c) : Retires p (x ++ y) a c := by
  induction first with
  | done => exact second
  | next one rest ih => exact .next one (ih second)

theorem Retires.toSteps {p : Program} {a b : State} {trace : List Access}
    (run : Retires p trace a b) : Steps p a b := by
  induction run with
  | done => exact .refl _
  | next one rest ih =>
    cases one with
    | exec running fetched leaf grant => exact .step (.exec running fetched) ih

theorem load_effect (base : BitVec 64) (s : State)
    (grant : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s =
      (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC := by
  change (if !s.mem.canRead (s.readReg64 .x0 + 0) 8 then _ else _) = _
  simp [grant, Memory.readSized, State.writeReg]

/-- Carry of the pinned model's subtract-with-flags comparison. -/
def compareFlags (a b : BitVec 64) : PState := (AddWithCarry64 a (~~~b) true).2

theorem compare_carry (a b : BitVec 64) :
    (compareFlags a b).c = decide (b.toNat ≤ a.toNat) := by
  have maxA := a.isLt
  have maxB := b.isLt
  let sum := 1#65 + ((~~~b).setWidth 65 + a.setWidth 65)
  have sumNat : sum.toNat = 2^64 - b.toNat + a.toNat := by
    simp only [sum, BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_not, BitVec.toNat_ofNat]
    omega
  change sum.msb = _
  rw [BitVec.msb_eq_decide, sumNat]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

theorem compare_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s =
      (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := by
  rfl

theorem branch_effect (base : BitVec 64) (s : State) (value : BitVec 64)
    (flags : s.pstate = compareFlags value 128) :
    (program base).evalInst (.bCond .CC 16) s =
      (if value.toNat < 128 then s.setPC (s.pc + 16) else s.advancePC) := by
  change (if !s.pstate.c then s.setPC (s.pc + 16) else s.advancePC) = _
  rw [flags, compare_carry]
  by_cases below : value.toNat < 128
  · simp [below, show ¬ 128 ≤ value.toNat by omega]
  · simp [below, show 128 ≤ value.toNat by omega]

theorem increment_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.addSubImm .W64 .ADD .x3 .x3 1 false) s =
      (s.writeReg64 .x3 (s.readReg64 .x3 + 1)).advancePC := by
  change (s.writeReg64 .x3 (evalAddSub .W64 .ADD (s.readReg64 .x3) 1 none).1).advancePC = _
  have add_exact (a b : BitVec 64) : (evalAddSub .W64 .ADD a b none).1 = a + b := by
    change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
    rw [BitVec.zero_add, BitVec.setWidth_add _ _ (by decide)]
    simp [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.add_comm]
  rw [add_exact]

theorem jump_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.b 0xfffffffffffffff0) s = s.setPC (s.pc + 0xfffffffffffffff0) := by
  rfl

theorem shift_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.bitfield .W64 .UBFM .x2 .x2 7 63) s =
      (s.writeReg64 .x2 (s.readReg64 .x2 >>> 7)).advancePC := by
  rfl

theorem store_effect (base : BitVec 64) (s : State)
    (grant : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) s =
      (s.setMem (s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x3))).advancePC := by
  change (if !s.mem.canWrite (s.readReg64 .x1 + 0) 8 then _ else _) = _
  simp [grant, Memory.writeSized]

theorem initialize_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0) s =
      (s.writeReg64 .x3 1).advancePC := by
  rfl

theorem zero_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) s =
      (s.writeReg64 .x0 0).advancePC := by
  rfl

theorem return_effect (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by
  rfl

theorem StepsN.toSteps {p : Program} {n : Nat} {a b : State}
    (steps : StepsN p n a b) : Steps p a b := by
  induction steps with
  | refl => exact .refl _
  | step one rest ih => exact .step one ih

theorem StepsN.trans {p : Program} {n m : Nat} {a b c : State}
    (first : StepsN p n a b) (second : StepsN p m b c) : StepsN p (n + m) a c := by
  induction first with
  | refl => simpa using second
  | step one rest ih =>
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using StepsN.step one (ih second)

set_option linter.unusedSimpArgs false in
/-- The local leaf has no external hooks, so each model step is deterministic. -/
theorem step_deterministic (base : BitVec 64) {initial left right : State}
    (first : Step (program base) initial left) (second : Step (program base) initial right) :
    left = right := by
  have noHooks (pc : BitVec 64) : (program base).externAt? pc = none := rfl
  cases first <;> cases second <;> simp_all [noHooks]

theorem stepsN_deterministic (base : BitVec 64) {n : Nat} {initial left right : State}
    (first : StepsN (program base) n initial left) (second : StepsN (program base) n initial right) :
    left = right := by
  induction first generalizing right with
  | refl => cases second; rfl
  | step one rest ih =>
    cases second with
    | step other tail =>
      have same := step_deterministic base one other
      subst same
      exact ih tail

/-- The input load and count initialization retire from the resident image. -/
theorem entry_steps {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base) (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    let afterLoad := (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s
    let afterInit := (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0) afterLoad
    StepsN (program base) 2 s afterInit := by
  dsimp only
  let afterLoad := (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s
  have first : Step (program base) s afterLoad := by
    exact step_instruction loaded running 0 (by simpa using pc)
  have effect : afterLoad = (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC :=
    load_effect base s readable
  have loadedNext : ImageLoaded base afterLoad.mem := by simpa [effect, State.advancePC, State.writeReg64] using loaded
  have runningNext : afterLoad.status = .Running := by simpa [effect, State.advancePC, State.writeReg64] using running
  have pcNext : afterLoad.pc = base + BitVec.ofNat 64 (4 * (1 : Fin 10).val) := by
    simp [effect, State.advancePC, State.writeReg64, pc]
  have second := step_instruction loadedNext runningNext 1 pcNext
  exact .step first (.step second (.refl _))

/-- The entry fetches and input read have exactly the declared addresses. -/
theorem entry_trace {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base) (readable : s.mem.canRead (s.readReg64 .x0) 8 = true) :
    let afterLoad := (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s
    let afterInit := (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0) afterLoad
    Retires (program base) [(base, some (s.readReg64 .x0)), (base + 4, none)] s afterInit := by
  dsimp only
  let afterLoad := (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s
  have first := observed_instruction loaded running 0 (by simpa using pc) (by simpa [accessGranted, instructions, evalAddrMode] using readable)
  have effect : afterLoad = (s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC :=
    load_effect base s readable
  have loadedNext : ImageLoaded base afterLoad.mem := by simpa [effect, State.advancePC, State.writeReg64] using loaded
  have runningNext : afterLoad.status = .Running := by simpa [effect, State.advancePC, State.writeReg64] using running
  have pcNext : afterLoad.pc = base + BitVec.ofNat 64 (4 * (1 : Fin 10).val) := by
    simp [effect, State.advancePC, State.writeReg64, pc]
  have second := observed_instruction loadedNext runningNext 1 pcNext (by trivial)
  have result := Retires.next first (Retires.next second (Retires.done _))
  change Retires (program base)
    [observe s (instructions[0]'(by decide)), observe afterLoad (instructions[1]'(by decide))] s
    ((program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0) afterLoad) at result
  have o1 : observe s (instructions[0]'(by decide)) = (base, some (s.readReg64 .x0)) := by
    simp [observe, instructions, evalAddrMode, pc]
  have o2 : observe afterLoad (instructions[1]'(by decide)) = (base + 4, none) := by
    simp [observe, instructions, effect, State.advancePC, State.writeReg64, pc]
  change Retires (program base) _ s
    ((program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0) afterLoad)
  simpa only [o1, o2] using result

/-- Machine-model loop body starting at the compare instruction. -/
def iteration (base : BitVec 64) (s : State) : State :=
  [.addSubImm .W64 .SUBS .xzr .x2 128 false, .bCond .CC 16,
   .bitfield .W64 .UBFM .x2 .x2 7 63, .addSubImm .W64 .ADD .x3 .x3 1 false,
   .b 0xfffffffffffffff0].foldl (fun state instruction => (program base).evalInst instruction state) s

/-- An eight-byte output store leaves every disjoint byte unchanged. -/
theorem write64_outside (m : Memory) (p a : BitVec 64) (v : BitVec 64)
    (outside : ∀ i : Fin 8, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write64 p v).cells a = m.cells a := by
  have h0 := outside 0
  have h1 := outside 1
  have h2 := outside 2
  have h3 := outside 3
  have h4 := outside 4
  have h5 := outside 5
  have h6 := outside 6
  have h7 := outside 7
  change a ≠ p + 0#64 at h0
  change a ≠ p + 1#64 at h1
  change a ≠ p + 2#64 at h2
  change a ≠ p + 3#64 at h3
  change a ≠ p + 4#64 at h4
  change a ≠ p + 5#64 at h5
  change a ≠ p + 6#64 at h6
  change a ≠ p + 7#64 at h7
  simp only [Memory.write64, Memory.write8, h0, h1, h2, h3, h4, h5, h6, h7, if_false]

/-- A store disjoint from the code keeps every instruction executable and unchanged. -/
theorem image_after_write64 {base p : BitVec 64} {m : Memory} (v : BitVec 64)
    (loaded : ImageLoaded base m)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ p + BitVec.ofNat 64 k.val) :
    ImageLoaded base (m.write64 p v) := by
  intro i
  obtain ⟨aligned, executable, word⟩ := loaded i
  have cell (j : Fin 4) := write64_outside m p
    (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val) v (disjoint i j)
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 0#64) at h0
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 1#64) at h1
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 2#64) at h2
  change (m.write64 p v).cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) = m.cells (base + BitVec.ofNat 64 (4 * i.val) + 3#64) at h3
  simp only [BitVec.add_zero, BitVec.add_assoc] at h0 h1 h2 h3
  refine ⟨aligned, ?_, ?_⟩
  · simpa [Memory.canExec, Memory.allPerm, Memory.perm, BitVec.add_assoc, h0, h1, h2, h3] using executable
  · simpa [Memory.read32, Memory.read8, BitVec.add_assoc, h0, h1, h2, h3] using word

/-- A continued loop iteration consists of five fetched model steps. -/
theorem iteration_steps {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 8) (continued : 128 ≤ (s.readReg64 .x2).toNat) :
    StepsN (program base) 5 s (iteration base s) := by
  let a := (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s
  let b := (program base).evalInst (.bCond .CC 16) a
  let c := (program base).evalInst (.bitfield .W64 .UBFM .x2 .x2 7 63) b
  let d := (program base).evalInst (.addSubImm .W64 .ADD .x3 .x3 1 false) c
  have ea : a = (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := compare_effect base s
  have eb : b = a.advancePC := by
    rw [show b = (program base).evalInst (.bCond .CC 16) a from rfl]
    rw [branch_effect _ _ (s.readReg64 .x2)]
    · simp [show ¬ (s.readReg64 .x2).toNat < 128 by omega]
    · simp [ea, State.advancePC, State.setPState]
  have ec : c = (b.writeReg64 .x2 (b.readReg64 .x2 >>> 7)).advancePC := shift_effect base b
  have ed : d = (c.writeReg64 .x3 (c.readReg64 .x3 + 1)).advancePC := increment_effect base c
  have one := step_instruction loaded running 2 (by simpa using pc)
  have two := step_instruction (base := base) (s := a) (by simpa [ea, State.advancePC, State.setPState] using loaded)
    (by simpa [ea, State.advancePC, State.setPState] using running) 3 (by simp [ea, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl)
  have three := step_instruction (base := base) (s := b) (by simpa [eb, ea, State.advancePC, State.setPState] using loaded)
    (by simpa [eb, ea, State.advancePC, State.setPState] using running) 4 (by simp [eb, ea, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl)
  have four := step_instruction (base := base) (s := c) (by simpa [ec, eb, ea, State.advancePC, State.setPState, State.writeReg64] using loaded)
    (by simpa [ec, eb, ea, State.advancePC, State.setPState, State.writeReg64] using running) 5 (by simp [ec, eb, ea, State.advancePC, State.setPState, State.writeReg64, pc, BitVec.add_assoc] <;> rfl)
  have five := step_instruction (base := base) (s := d) (by simpa [ed, ec, eb, ea, State.advancePC, State.setPState, State.writeReg64] using loaded)
    (by simpa [ed, ec, eb, ea, State.advancePC, State.setPState, State.writeReg64] using running) 6 (by simp [ed, ec, eb, ea, State.advancePC, State.setPState, State.writeReg64, pc, BitVec.add_assoc] <;> rfl)
  exact .step one (.step two (.step three (.step four (.step five (.refl _)))))


theorem iteration_trace {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 8) (continued : 128 ≤ (s.readReg64 .x2).toNat) :
    Retires (program base) (iterationTrace base) s (iteration base s) := by
  let a := (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s
  let b := (program base).evalInst (.bCond .CC 16) a
  let c := (program base).evalInst (.bitfield .W64 .UBFM .x2 .x2 7 63) b
  let d := (program base).evalInst (.addSubImm .W64 .ADD .x3 .x3 1 false) c
  have ea : a = (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := compare_effect base s
  have eb : b = a.advancePC := by
    rw [show b = (program base).evalInst (.bCond .CC 16) a from rfl]
    rw [branch_effect _ _ (s.readReg64 .x2)]
    · simp [show ¬ (s.readReg64 .x2).toNat < 128 by omega]
    · simp [ea, State.advancePC, State.setPState]
  have ec : c = (b.writeReg64 .x2 (b.readReg64 .x2 >>> 7)).advancePC := shift_effect base b
  have ed : d = (c.writeReg64 .x3 (c.readReg64 .x3 + 1)).advancePC := increment_effect base c
  have one := observed_instruction loaded running 2 (by simpa using pc) (by trivial)
  have two := observed_instruction (base := base) (s := a) (by simpa [ea, State.advancePC, State.setPState] using loaded)
    (by simpa [ea, State.advancePC, State.setPState] using running) 3 (by simp [ea, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl) (by trivial)
  have three := observed_instruction (base := base) (s := b) (by simpa [eb, ea, State.advancePC, State.setPState] using loaded)
    (by simpa [eb, ea, State.advancePC, State.setPState] using running) 4 (by simp [eb, ea, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl) (by trivial)
  have four := observed_instruction (base := base) (s := c) (by simpa [ec, eb, ea, State.advancePC, State.setPState, State.writeReg64] using loaded)
    (by simpa [ec, eb, ea, State.advancePC, State.setPState, State.writeReg64] using running) 5 (by simp [ec, eb, ea, State.advancePC, State.setPState, State.writeReg64, pc, BitVec.add_assoc] <;> rfl) (by trivial)
  have five := observed_instruction (base := base) (s := d) (by simpa [ed, ec, eb, ea, State.advancePC, State.setPState, State.writeReg64] using loaded)
    (by simpa [ed, ec, eb, ea, State.advancePC, State.setPState, State.writeReg64] using running) 6 (by simp [ed, ec, eb, ea, State.advancePC, State.setPState, State.writeReg64, pc, BitVec.add_assoc] <;> rfl) (by trivial)
  have result := Retires.next one (Retires.next two (Retires.next three (Retires.next four (Retires.next five (Retires.done _)))))
  change Retires (program base)
    [observe s (instructions[2]'(by decide)), observe a (instructions[3]'(by decide)), observe b (instructions[4]'(by decide)), observe c (instructions[5]'(by decide)), observe d (instructions[6]'(by decide))] s (iteration base s) at result
  simpa [iterationTrace, observe, instructions, evalAddrMode, ea, eb, ec, ed, State.advancePC, State.setPState, State.setPC, State.setMem, State.writeReg64, pc, BitVec.add_assoc] using result


theorem iteration_effect (base : BitVec 64) (s : State)
    (continued : 128 ≤ (s.readReg64 .x2).toNat) :
    let t := iteration base s
    t.readReg64 .x2 = s.readReg64 .x2 >>> 7 ∧
    t.readReg64 .x3 = s.readReg64 .x3 + 1 ∧
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x1 = s.readReg64 .x1 ∧
    t.readReg64 .lr = s.readReg64 .lr ∧ t.mem = s.mem ∧ t.pc = s.pc ∧
    t.sp = s.sp ∧ t.status = s.status := by
  unfold iteration
  simp only [List.foldl_cons, List.foldl_nil]
  rw [compare_effect]
  have flags : ((s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC).pstate =
      compareFlags (s.readReg64 .x2) 128 := rfl
  rw [branch_effect _ _ (s.readReg64 .x2) flags]
  simp only [show ¬ (s.readReg64 .x2).toNat < 128 by omega, if_false]
  rw [shift_effect, increment_effect, jump_effect]
  simp [State.readReg64, State.writeReg64, State.setPState, State.advancePC, State.setPC,
    RegFile.read, RegFile.write]
  bv_decide

/-- A loop iteration preserves every non-scratch general register. -/
theorem iteration_register (base : BitVec 64) (s : State) (i : BitVec 5)
    (not2 : i ≠ 2#5) (not3 : i ≠ 3#5)
    (continued : 128 ≤ (s.readReg64 .x2).toNat) :
    (iteration base s).regs.read i = s.regs.read i := by
  unfold iteration
  simp only [List.foldl_cons, List.foldl_nil]
  rw [compare_effect]
  have flags : ((s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC).pstate =
      compareFlags (s.readReg64 .x2) 128 := rfl
  rw [branch_effect _ _ (s.readReg64 .x2) flags]
  simp only [show ¬ (s.readReg64 .x2).toNat < 128 by omega, if_false]
  rw [shift_effect, increment_effect, jump_effect]
  simp [State.writeReg64, State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write, not2, not3]

theorem iteration_ambient (base : BitVec 64) (s : State)
    (continued : 128 ≤ (s.readReg64 .x2).toNat) :
    ambient (iteration base s) = ambient s := by
  unfold iteration
  simp only [List.foldl_cons, List.foldl_nil]
  rw [compare_effect]
  have flags : ((s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC).pstate =
      compareFlags (s.readReg64 .x2) 128 := rfl
  rw [branch_effect _ _ (s.readReg64 .x2) flags]
  simp only [show ¬ (s.readReg64 .x2).toNat < 128 by omega, if_false]
  rw [shift_effect, increment_effect, jump_effect]
  simp [ambient, State.writeReg64, State.setPState, State.advancePC, State.setPC]


/-- Return path from the loop head, with an output store and zero status. -/
def finish (base : BitVec 64) (s : State) : State :=
  [.addSubImm .W64 .SUBS .xzr .x2 128 false, .bCond .CC 16,
   .str .X64 .x3 (.Offset .x1 0), .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr].foldl (fun state instruction => (program base).evalInst instruction state) s

/-- The terminating branch, store and return retire from the resident image. -/
theorem finish_steps {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 8) (done : (s.readReg64 .x2).toNat < 128)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    StepsN (program base) 5 s (finish base s) := by
  let a := (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s
  let b := (program base).evalInst (.bCond .CC 16) a
  let c := (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) b
  let d := (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) c
  have ea : a = (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := compare_effect base s
  have eb : b = a.setPC (a.pc + 16) := by
    rw [show b = (program base).evalInst (.bCond .CC 16) a from rfl]
    rw [branch_effect _ _ (s.readReg64 .x2)]
    · simp [done]
    · simp [ea, State.advancePC, State.setPState]
  have writeB : b.mem.canWrite (b.readReg64 .x1) 8 = true := by
    simpa [eb, ea, State.setPC, State.advancePC, State.setPState, State.readReg64] using writable
  have ec : c = (b.setMem (b.mem.write64 (b.readReg64 .x1) (b.readReg64 .x3))).advancePC := store_effect base b writeB
  have ed : d = (c.writeReg64 .x0 0).advancePC := zero_effect base c
  have imageB : ImageLoaded base b.mem := by simpa [eb, ea, State.setPC, State.advancePC, State.setPState] using loaded
  have disjointB : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ b.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    simpa [eb, ea, State.setPC, State.advancePC, State.setPState, State.readReg64] using disjoint
  have imageC : ImageLoaded base c.mem := by
    simpa [ec, State.advancePC, State.setMem] using image_after_write64 (b.readReg64 .x3) imageB disjointB
  have one := step_instruction loaded running 2 (by simpa using pc)
  have two := step_instruction (base := base) (s := a) (by simpa [ea, State.advancePC, State.setPState] using loaded)
    (by simpa [ea, State.advancePC, State.setPState] using running) 3 (by simp [ea, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl)
  have three := step_instruction (base := base) (s := b) imageB
    (by simpa [eb, ea, State.setPC, State.advancePC, State.setPState] using running) 7 (by simp [eb, ea, State.setPC, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl)
  have four := step_instruction (base := base) (s := c) imageC
    (by simpa [ec, eb, ea, State.setMem, State.setPC, State.advancePC, State.setPState] using running) 8 (by simp [ec, eb, ea, State.setMem, State.setPC, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl)
  have five := step_instruction (base := base) (s := d) (by simpa [ed, State.advancePC, State.writeReg64] using imageC)
    (by simpa [ed, ec, eb, ea, State.writeReg64, State.setMem, State.setPC, State.advancePC, State.setPState] using running) 9 (by simp [ed, ec, eb, ea, State.writeReg64, State.setMem, State.setPC, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl)
  exact .step one (.step two (.step three (.step four (.step five (.refl _)))))


theorem finish_trace {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running)
    (pc : s.pc = base + 8) (done : (s.readReg64 .x2).toNat < 128)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    Retires (program base) (finishTrace base (s.readReg64 .x1)) s (finish base s) := by
  let a := (program base).evalInst (.addSubImm .W64 .SUBS .xzr .x2 128 false) s
  let b := (program base).evalInst (.bCond .CC 16) a
  let c := (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) b
  let d := (program base).evalInst (.moveWide .W64 .MOVZ .x0 0 0) c
  have ea : a = (s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC := compare_effect base s
  have eb : b = a.setPC (a.pc + 16) := by
    rw [show b = (program base).evalInst (.bCond .CC 16) a from rfl]
    rw [branch_effect _ _ (s.readReg64 .x2)]
    · simp [done]
    · simp [ea, State.advancePC, State.setPState]
  have writeB : b.mem.canWrite (b.readReg64 .x1) 8 = true := by
    simpa [eb, ea, State.setPC, State.advancePC, State.setPState, State.readReg64] using writable
  have ec : c = (b.setMem (b.mem.write64 (b.readReg64 .x1) (b.readReg64 .x3))).advancePC := store_effect base b writeB
  have ed : d = (c.writeReg64 .x0 0).advancePC := zero_effect base c
  have imageB : ImageLoaded base b.mem := by simpa [eb, ea, State.setPC, State.advancePC, State.setPState] using loaded
  have disjointB : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠ b.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    simpa [eb, ea, State.setPC, State.advancePC, State.setPState, State.readReg64] using disjoint
  have imageC : ImageLoaded base c.mem := by
    simpa [ec, State.advancePC, State.setMem] using image_after_write64 (b.readReg64 .x3) imageB disjointB
  have one := observed_instruction loaded running 2 (by simpa using pc) (by trivial)
  have two := observed_instruction (base := base) (s := a) (by simpa [ea, State.advancePC, State.setPState] using loaded)
    (by simpa [ea, State.advancePC, State.setPState] using running) 3 (by simp [ea, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl) (by trivial)
  have three := observed_instruction (base := base) (s := b) imageB
    (by simpa [eb, ea, State.setPC, State.advancePC, State.setPState] using running) 7 (by simp [eb, ea, State.setPC, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl) (by change b.mem.canWrite (b.readReg64 .x1 + 0) 8 = true; simpa using writeB)
  have four := observed_instruction (base := base) (s := c) imageC
    (by simpa [ec, eb, ea, State.setMem, State.setPC, State.advancePC, State.setPState] using running) 8 (by simp [ec, eb, ea, State.setMem, State.setPC, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl) (by trivial)
  have five := observed_instruction (base := base) (s := d) (by simpa [ed, State.advancePC, State.writeReg64] using imageC)
    (by simpa [ed, ec, eb, ea, State.writeReg64, State.setMem, State.setPC, State.advancePC, State.setPState] using running) 9 (by simp [ed, ec, eb, ea, State.writeReg64, State.setMem, State.setPC, State.advancePC, State.setPState, pc, BitVec.add_assoc] <;> rfl) (by trivial)
  have result := Retires.next one (Retires.next two (Retires.next three (Retires.next four (Retires.next five (Retires.done _)))))
  change Retires (program base)
    [observe s (instructions[2]'(by decide)), observe a (instructions[3]'(by decide)), observe b (instructions[7]'(by decide)), observe c (instructions[8]'(by decide)), observe d (instructions[9]'(by decide))] s (finish base s) at result
  simpa [finishTrace, observe, instructions, evalAddrMode, ea, eb, ec, ed, State.advancePC, State.setPState, State.setPC, State.setMem, State.writeReg64, pc, BitVec.add_assoc] using result


theorem finish_effect (base : BitVec 64) (s : State)
    (done : (s.readReg64 .x2).toNat < 128)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    let t := finish base s
    t.mem = s.mem.write64 (s.readReg64 .x1) (s.readReg64 .x3) ∧
    t.readReg64 .x0 = 0 ∧ t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  rw [compare_effect]
  have flags : ((s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC).pstate =
      compareFlags (s.readReg64 .x2) 128 := rfl
  rw [branch_effect _ _ (s.readReg64 .x2) flags]
  simp only [done, if_true]
  rw [store_effect]
  · rw [zero_effect, return_effect]
    simp [State.readReg64, State.writeReg64, State.setPState, State.advancePC,
      State.setPC, State.setMem, RegFile.read, RegFile.write]
  · simpa [State.readReg64, State.setPState, State.advancePC, State.setPC] using writable

/-- The return path changes only the status scratch register. -/
theorem finish_register (base : BitVec 64) (s : State) (i : BitVec 5)
    (not0 : i ≠ 0#5) (done : (s.readReg64 .x2).toNat < 128)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    (finish base s).regs.read i = s.regs.read i := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  rw [compare_effect]
  have flags : ((s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC).pstate =
      compareFlags (s.readReg64 .x2) 128 := rfl
  rw [branch_effect _ _ (s.readReg64 .x2) flags]
  simp only [done, if_true]
  rw [store_effect]
  · rw [zero_effect, return_effect]
    simp [State.writeReg64, State.setPState, State.advancePC, State.setPC, State.setMem,
      RegFile.read, RegFile.write, not0]
  · simpa [State.readReg64, State.setPState, State.advancePC, State.setPC] using writable

theorem finish_ambient (base : BitVec 64) (s : State)
    (done : (s.readReg64 .x2).toNat < 128)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    ambient (finish base s) = ambient s := by
  unfold finish
  simp only [List.foldl_cons, List.foldl_nil]
  rw [compare_effect]
  have flags : ((s.setPState (compareFlags (s.readReg64 .x2) 128)).advancePC).pstate =
      compareFlags (s.readReg64 .x2) 128 := rfl
  rw [branch_effect _ _ (s.readReg64 .x2) flags]
  simp only [done, if_true]
  rw [store_effect]
  · rw [zero_effect, return_effect]
    simp [ambient, State.writeReg64, State.setPState, State.advancePC, State.setPC, State.setMem]
  · simpa [State.readReg64, State.setPState, State.advancePC, State.setPC] using writable


/-- Fuelled machine execution from a loop head. Exhaustion is observable as none. -/
def runLoop (base : BitVec 64) : Nat → State → Option State
  | 0, _ => none
  | fuel + 1, s =>
    if (s.readReg64 .x2).toNat < 128 then some (finish base s)
    else runLoop base fuel (iteration base s)

theorem steps_trans {p : Program} {a b c : State} (first : Steps p a b) (second : Steps p b c) :
    Steps p a c := by
  induction first with
  | refl => exact second
  | step one rest ih => exact .step one (ih second)

/-- Any successful bounded loop execution is a real sequence of fetched steps. -/
theorem runLoop_steps {base : BitVec 64} {s final : State} (fuel : Nat)
    (run : runLoop base fuel s = some final) (loaded : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 8)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    Steps (program base) s final := by
  induction fuel generalizing s with
  | zero => simp [runLoop] at run
  | succ fuel ih =>
    by_cases done : (s.readReg64 .x2).toNat < 128
    · have result : finish base s = final := by simpa [runLoop, done] using run
      rw [← result]
      exact (finish_steps loaded running pc done writable disjoint).toSteps
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have effect := iteration_effect base s more
      have nextRun : runLoop base fuel (iteration base s) = some final := by simpa [runLoop, done] using run
      have nextLoaded : ImageLoaded base (iteration base s).mem := by simpa [effect.2.2.2.2.2.1] using loaded
      have nextRunning : (iteration base s).status = .Running := by simpa [effect.2.2.2.2.2.2.2.2] using running
      have nextPC : (iteration base s).pc = base + 8 := by simpa [effect.2.2.2.2.2.2.1] using pc
      have nextWritable : (iteration base s).mem.canWrite ((iteration base s).readReg64 .x1) 8 = true := by
        simpa [effect.2.2.2.1, effect.2.2.2.2.2.1] using writable
      have nextDisjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
          base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
            (iteration base s).readReg64 .x1 + BitVec.ofNat 64 k.val := by
        simpa [effect.2.2.2.1] using disjoint
      exact steps_trans (iteration_steps loaded running pc more).toSteps
        (ih nextRun nextLoaded nextRunning nextPC nextWritable nextDisjoint)


theorem runLoop_trace {base : BitVec 64} {s final : State} (fuel : Nat)
    (run : runLoop base fuel s = some final) (loaded : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 8)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    Retires (program base) ((List.replicate (lengthAux (s.readReg64 .x2).toNat fuel - 1) (iterationTrace base)).flatten ++ finishTrace base (s.readReg64 .x1)) s final := by
  induction fuel generalizing s with
  | zero => simp [runLoop] at run
  | succ fuel ih =>
    by_cases done : (s.readReg64 .x2).toNat < 128
    · have result : finish base s = final := by simpa [runLoop, done] using run
      rw [← result]
      simpa [lengthAux, done] using finish_trace loaded running pc done writable disjoint
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have effect := iteration_effect base s more
      have nextRun : runLoop base fuel (iteration base s) = some final := by simpa [runLoop, done] using run
      have nextLoaded : ImageLoaded base (iteration base s).mem := by simpa [effect.2.2.2.2.2.1] using loaded
      have nextRunning : (iteration base s).status = .Running := by simpa [effect.2.2.2.2.2.2.2.2] using running
      have nextPC : (iteration base s).pc = base + 8 := by simpa [effect.2.2.2.2.2.2.1] using pc
      have nextWritable : (iteration base s).mem.canWrite ((iteration base s).readReg64 .x1) 8 = true := by
        simpa [effect.2.2.2.1, effect.2.2.2.2.2.1] using writable
      have nextDisjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
          base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
            (iteration base s).readReg64 .x1 + BitVec.ofNat 64 k.val := by
        simpa [effect.2.2.2.1] using disjoint
      have reduced : ((iteration base s).readReg64 .x2).toNat = (s.readReg64 .x2).toNat / 128 := by
        rw [effect.1]
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have fuelPositive : 0 < fuel := by
        cases fuel with
        | zero => simp [runLoop] at nextRun
        | succ n => omega
      have pos := lengthAux_pos fuel ((s.readReg64 .x2).toNat / 128) fuelPositive
      have tail := ih nextRun nextLoaded nextRunning nextPC nextWritable nextDisjoint
      rw [effect.2.2.2.1, reduced] at tail
      have joined := (iteration_trace loaded running pc more).trans tail
      have arith : 1 + lengthAux ((s.readReg64 .x2).toNat / 128) fuel - 1 =
          Nat.succ (lengthAux ((s.readReg64 .x2).toNat / 128) fuel - 1) := by omega
      simpa [lengthAux, done, arith, List.replicate_succ, List.flatten_cons, List.append_assoc] using joined

/-- Successful fetched loop execution has at most five steps per unit of fuel. -/
theorem runLoop_steps_bound {base : BitVec 64} {s final : State} (fuel : Nat)
    (run : runLoop base fuel s = some final) (loaded : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base + 8)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    ∃ n, n ≤ 5 * fuel ∧ StepsN (program base) n s final := by
  induction fuel generalizing s with
  | zero => simp [runLoop] at run
  | succ fuel ih =>
    by_cases done : (s.readReg64 .x2).toNat < 128
    · have result : finish base s = final := by simpa [runLoop, done] using run
      rw [← result]
      exact ⟨5, by omega, finish_steps loaded running pc done writable disjoint⟩
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have effect := iteration_effect base s more
      have nextRun : runLoop base fuel (iteration base s) = some final := by simpa [runLoop, done] using run
      have nextLoaded : ImageLoaded base (iteration base s).mem := by simpa [effect.2.2.2.2.2.1] using loaded
      have nextRunning : (iteration base s).status = .Running := by simpa [effect.2.2.2.2.2.2.2.2] using running
      have nextPC : (iteration base s).pc = base + 8 := by simpa [effect.2.2.2.2.2.2.1] using pc
      have nextWritable : (iteration base s).mem.canWrite ((iteration base s).readReg64 .x1) 8 = true := by
        simpa [effect.2.2.2.1, effect.2.2.2.2.2.1] using writable
      have nextDisjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
          base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
            (iteration base s).readReg64 .x1 + BitVec.ofNat 64 k.val := by
        simpa [effect.2.2.2.1] using disjoint
      obtain ⟨n, bound, tail⟩ := ih nextRun nextLoaded nextRunning nextPC nextWritable nextDisjoint
      exact ⟨5 + n, by omega, (iteration_steps loaded running pc more).trans tail⟩

theorem runLoop_register {base : BitVec 64} {s final : State} (fuel : Nat) (i : BitVec 5)
    (not0 : i ≠ 0#5) (not2 : i ≠ 2#5) (not3 : i ≠ 3#5)
    (run : runLoop base fuel s = some final)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    final.regs.read i = s.regs.read i := by
  induction fuel generalizing s with
  | zero => simp [runLoop] at run
  | succ fuel ih =>
    by_cases done : (s.readReg64 .x2).toNat < 128
    · have result : finish base s = final := by simpa [runLoop, done] using run
      rw [← result]
      exact finish_register base s i not0 done writable
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have effect := iteration_effect base s more
      have nextRun : runLoop base fuel (iteration base s) = some final := by simpa [runLoop, done] using run
      have nextWritable : (iteration base s).mem.canWrite ((iteration base s).readReg64 .x1) 8 = true := by
        simpa [effect.2.2.2.1, effect.2.2.2.2.2.1] using writable
      exact (ih nextRun nextWritable).trans (iteration_register base s i not2 not3 more)

theorem runLoop_ambient {base : BitVec 64} {s final : State} (fuel : Nat)
    (run : runLoop base fuel s = some final)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    ambient final = ambient s := by
  induction fuel generalizing s with
  | zero => simp [runLoop] at run
  | succ fuel ih =>
    by_cases done : (s.readReg64 .x2).toNat < 128
    · have result : finish base s = final := by simpa [runLoop, done] using run
      rw [← result]
      exact finish_ambient base s done writable
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have effect := iteration_effect base s more
      have nextRun : runLoop base fuel (iteration base s) = some final := by simpa [runLoop, done] using run
      have nextWritable : (iteration base s).mem.canWrite ((iteration base s).readReg64 .x1) 8 = true := by
        simpa [effect.2.2.2.1, effect.2.2.2.2.2.1] using writable
      exact (ih nextRun nextWritable).trans (iteration_ambient base s more)

theorem runLoop_effect (base : BitVec 64) (fuel : Nat) (s : State)
    (positive : 0 < fuel) (bound : (s.readReg64 .x2).toNat < 128 ^ fuel)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    ∃ final, runLoop base fuel s = some final ∧
      final.mem = s.mem.write64 (s.readReg64 .x1)
        (s.readReg64 .x3 + BitVec.ofNat 64 (lengthAux (s.readReg64 .x2).toNat fuel - 1)) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    by_cases done : (s.readReg64 .x2).toNat < 128
    · refine ⟨finish base s, ?_, ?_⟩
      · simp [runLoop, done]
      · have effect := finish_effect base s done writable
        simpa [lengthAux, done] using effect
    · have more : 128 ≤ (s.readReg64 .x2).toNat := by omega
      have effect := iteration_effect base s more
      have reduced : ((iteration base s).readReg64 .x2).toNat =
          (s.readReg64 .x2).toNat / 128 := by
        rw [effect.1]
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have fuelPositive : 0 < fuel := by
        cases fuel with
        | zero => simp at bound; omega
        | succ n => omega
      have smaller : ((iteration base s).readReg64 .x2).toNat < 128 ^ fuel := by
        rw [reduced]
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).2
        simpa [Nat.pow_succ, Nat.mul_comm] using bound
      have writeNext : (iteration base s).mem.canWrite ((iteration base s).readReg64 .x1) 8 = true := by
        simpa [effect.2.2.2.1, effect.2.2.2.2.2.1] using writable
      obtain ⟨final, run, output, status, pc, sp, state⟩ := ih (iteration base s) fuelPositive smaller writeNext
      refine ⟨final, ?_, ?_⟩
      · simpa [runLoop, done] using run
      · refine ⟨?_, status, ?_, ?_, ?_⟩
        · rw [output, effect.2.2.2.1, effect.2.2.2.2.2.1, effect.2.1, reduced]
          simp only [lengthAux, done, if_false]
          have pos := lengthAux_pos fuel ((s.readReg64 .x2).toNat / 128) fuelPositive
          have arith : 1 + lengthAux ((s.readReg64 .x2).toNat / 128) fuel - 1 =
              1 + (lengthAux ((s.readReg64 .x2).toNat / 128) fuel - 1) := by omega
          rw [arith, BitVec.ofNat_add]
          simp [BitVec.add_assoc]
        · simpa [effect.2.2.2.2.1] using pc
        · simpa [effect.2.2.2.2.2.2.2.1] using sp
        · simpa [effect.2.2.2.2.2.2.2.2] using state

/-- Executes the decoded load and initialization, then the bounded loop. -/
def invoke (base : BitVec 64) (s : State) : Option State :=
  runLoop base 10 ((program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0)
    ((program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s))

/-- The ISA semantics executes the computation for every 64-bit input, producing
    the length of the pinned EthLib encoder. This theorem describes instruction
    evaluation; fetch/retirement and artifact identity are separate obligations. -/
theorem invoke_effect (base : BitVec 64) (s : State)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    ∃ final, invoke base s = some final ∧
      final.mem = s.mem.write64 (s.readReg64 .x1)
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))))) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status := by
  unfold invoke
  rw [load_effect base s readable, initialize_effect]
  let initial := ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC.writeReg64 .x3 1).advancePC
  change ∃ final, runLoop base 10 initial = some final ∧ _
  have regs : initial.readReg64 .x2 = s.mem.read64 (s.readReg64 .x0) ∧
      initial.readReg64 .x3 = 1 ∧ initial.readReg64 .x1 = s.readReg64 .x1 ∧
      initial.readReg64 .lr = s.readReg64 .lr ∧ initial.mem = s.mem ∧
      initial.sp = s.sp ∧ initial.status = s.status := by
    simp [initial, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write]
  have bound : (initial.readReg64 .x2).toNat < 128 ^ 10 := by
    have range := (initial.readReg64 .x2).isLt
    omega
  have allowed : initial.mem.canWrite (initial.readReg64 .x1) 8 = true := by
    simpa [regs.2.2.1, regs.2.2.2.2.1] using writable
  obtain ⟨final, run, output, status, pc, sp, state⟩ :=
    runLoop_effect base 10 initial (by decide) bound allowed
  refine ⟨final, run, ?_, status, ?_, ?_, ?_⟩
  · rw [output, regs.2.2.1, regs.2.2.2.2.1, regs.2.1, regs.1]
    rw [reference_eq_lengthAux]
    have nonzero := lengthAux_pos 10 (s.mem.read64 (s.readReg64 .x0)).toNat (by decide)
    change s.mem.write64 (s.readReg64 .x1)
      (BitVec.ofNat 64 1 + BitVec.ofNat 64 (lengthAux (s.mem.read64 (s.readReg64 .x0)).toNat 10 - 1)) =
      s.mem.write64 (s.readReg64 .x1) (BitVec.ofNat 64 (lengthAux (s.mem.read64 (s.readReg64 .x0)).toNat 10))
    rw [← BitVec.ofNat_add]
    have arith : 1 + (lengthAux (s.mem.read64 (s.readReg64 .x0)).toNat 10 - 1) =
        lengthAux (s.mem.read64 (s.readReg64 .x0)).toNat 10 := by omega
    rw [arith]
  · simpa [regs.2.2.2.1] using pc
  · simpa [regs.2.2.2.2.2.1] using sp
  · simpa [regs.2.2.2.2.2.2] using state

/-- Connect a successful invocation to fetched execution of the exact resident image. -/
theorem invoke_steps {base : BitVec 64} {s final : State}
    (run : invoke base s = some final) (loaded : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    Steps (program base) s final := by
  let initial := (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0)
    ((program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s)
  have initialEq : initial = ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC.writeReg64 .x3 1).advancePC := by
    simp only [initial, load_effect base s readable, initialize_effect]
  have loadedNext : ImageLoaded base initial.mem := by simpa [initialEq, State.writeReg64, State.advancePC] using loaded
  have runningNext : initial.status = .Running := by simpa [initialEq, State.writeReg64, State.advancePC] using running
  have pcNext : initial.pc = base + 8 := by simp [initialEq, State.writeReg64, State.advancePC, pc, BitVec.add_assoc]
  have writeNext : initial.mem.canWrite (initial.readReg64 .x1) 8 = true := by
    simpa [initialEq, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using writable
  have disjointNext : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        initial.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    simpa [initialEq, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using disjoint
  have tail := runLoop_steps 10 (show runLoop base 10 initial = some final from run)
    loadedNext runningNext pcNext writeNext disjointNext
  exact steps_trans (entry_steps loaded running pc readable).toSteps tail


theorem invoke_trace {base : BitVec 64} {s final : State}
    (run : invoke base s = some final) (loaded : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    Retires (program base) (callTrace base (s.readReg64 .x0) (s.readReg64 .x1)
      (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))) - 1)) s final := by
  let initial := (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0)
    ((program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s)
  have initialEq : initial = ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC.writeReg64 .x3 1).advancePC := by
    simp only [initial, load_effect base s readable, initialize_effect]
  have loadedNext : ImageLoaded base initial.mem := by simpa [initialEq, State.writeReg64, State.advancePC] using loaded
  have runningNext : initial.status = .Running := by simpa [initialEq, State.writeReg64, State.advancePC] using running
  have pcNext : initial.pc = base + 8 := by simp [initialEq, State.writeReg64, State.advancePC, pc, BitVec.add_assoc]
  have writeNext : initial.mem.canWrite (initial.readReg64 .x1) 8 = true := by
    simpa [initialEq, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using writable
  have disjointNext : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        initial.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    simpa [initialEq, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using disjoint
  have tail := runLoop_trace 10 (show runLoop base 10 initial = some final from run)
    loadedNext runningNext pcNext writeNext disjointNext
  have joined := (entry_trace loaded running pc readable).trans tail
  simpa [callTrace, reference_eq_lengthAux, initialEq, State.readReg64, State.writeReg64,
    State.advancePC, RegFile.read, RegFile.write] using joined

theorem invoke_steps_bound {base : BitVec 64} {s final : State}
    (run : invoke base s = some final) (loaded : ImageLoaded base s.mem)
    (running : s.status = .Running) (pc : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    ∃ n, n ≤ 52 ∧ StepsN (program base) n s final := by
  let initial := (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0)
    ((program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s)
  have initialEq : initial = ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC.writeReg64 .x3 1).advancePC := by
    simp only [initial, load_effect base s readable, initialize_effect]
  have loadedNext : ImageLoaded base initial.mem := by simpa [initialEq, State.writeReg64, State.advancePC] using loaded
  have runningNext : initial.status = .Running := by simpa [initialEq, State.writeReg64, State.advancePC] using running
  have pcNext : initial.pc = base + 8 := by simp [initialEq, State.writeReg64, State.advancePC, pc, BitVec.add_assoc]
  have writeNext : initial.mem.canWrite (initial.readReg64 .x1) 8 = true := by
    simpa [initialEq, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using writable
  have disjointNext : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        initial.readReg64 .x1 + BitVec.ofNat 64 k.val := by
    simpa [initialEq, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using disjoint
  obtain ⟨n, bound, tail⟩ := runLoop_steps_bound 10 (show runLoop base 10 initial = some final from run)
    loadedNext runningNext pcNext writeNext disjointNext
  exact ⟨2 + n, by omega, (entry_steps loaded running pc readable).trans tail⟩

/-- All registers other than the three documented scratch registers are preserved. -/
theorem invoke_register {base : BitVec 64} {s final : State} (i : BitVec 5)
    (not0 : i ≠ 0#5) (not2 : i ≠ 2#5) (not3 : i ≠ 3#5)
    (run : invoke base s = some final)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    final.regs.read i = s.regs.read i := by
  let initial := (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0)
    ((program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s)
  have initialEq : initial = ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC.writeReg64 .x3 1).advancePC := by
    simp only [initial, load_effect base s readable, initialize_effect]
  have writeNext : initial.mem.canWrite (initial.readReg64 .x1) 8 = true := by
    simpa [initialEq, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using writable
  have result := runLoop_register 10 i not0 not2 not3 (show runLoop base 10 initial = some final from run) writeNext
  simpa [initialEq, State.writeReg64, State.advancePC, RegFile.read, RegFile.write, not2, not3] using result

theorem invoke_ambient {base : BitVec 64} {s final : State}
    (run : invoke base s = some final)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true) :
    ambient final = ambient s := by
  let initial := (program base).evalInst (.moveWide .W64 .MOVZ .x3 1 0)
    ((program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s)
  have initialEq : initial = ((s.writeReg64 .x2 (s.mem.read64 (s.readReg64 .x0))).advancePC.writeReg64 .x3 1).advancePC := by
    simp only [initial, load_effect base s readable, initialize_effect]
  have writeNext : initial.mem.canWrite (initial.readReg64 .x1) 8 = true := by
    simpa [initialEq, State.readReg64, State.writeReg64, State.advancePC, RegFile.read, RegFile.write] using writable
  have result := runLoop_ambient 10 (show runLoop base 10 initial = some final from run) writeNext
  simpa [initialEq, ambient, State.writeReg64, State.advancePC] using result

/-- Fetched ARM64 execution returns the pinned EthLib reference length. -/
theorem invoke_refinement {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    ∃ final, Steps (program base) s final ∧
      final.mem = s.mem.write64 (s.readReg64 .x1)
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))))) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status := by
  obtain ⟨final, run, output, status, ret, sp, state⟩ := invoke_effect base s readable writable
  exact ⟨final, invoke_steps run loaded running pc readable writable disjoint, output, status, ret, sp, state⟩

/-- Fetched execution, functional result, exact memory and register frame together. -/
theorem invoke_refinement_frame {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    ∃ final, Steps (program base) s final ∧
      final.mem = s.mem.write64 (s.readReg64 .x1)
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))))) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i) := by
  obtain ⟨final, run, output, status, ret, sp, state⟩ := invoke_effect base s readable writable
  refine ⟨final, invoke_steps run loaded running pc readable writable disjoint, output, status, ret, sp, state, ?_⟩
  intro i not0 not2 not3
  exact invoke_register i not0 not2 not3 run readable writable

theorem invoke_refinement_bounded {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    ∃ final n, n ≤ 52 ∧ StepsN (program base) n s final ∧
      final.mem = s.mem.write64 (s.readReg64 .x1)
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))))) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i) := by
  obtain ⟨final, run, output, status, ret, sp, state⟩ := invoke_effect base s readable writable
  obtain ⟨n, bound, steps⟩ := invoke_steps_bound run loaded running pc readable writable disjoint
  refine ⟨final, n, bound, steps, output, status, ret, sp, state, ?_⟩
  intro i not0 not2 not3
  exact invoke_register i not0 not2 not3 run readable writable

/-- Every execution of the proven length reaches the same result. -/
theorem invoke_refinement_deterministic {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    ∃ final n, n ≤ 52 ∧ StepsN (program base) n s final ∧
      (∀ other, StepsN (program base) n s other → other = final) ∧
      final.mem = s.mem.write64 (s.readReg64 .x1)
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))))) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i) := by
  obtain ⟨final, n, bound, steps, output, status, ret, sp, state, regs⟩ :=
    invoke_refinement_bounded loaded running pc readable writable disjoint
  refine ⟨final, n, bound, steps, ?_, output, status, ret, sp, state, regs⟩
  intro other otherSteps
  exact stepsN_deterministic base otherSteps steps

/-- Exact fetched instruction and data-address trace, together with the full
    functional and ABI frame of a terminating invocation. -/
theorem invoke_refinement_traced {base : BitVec 64} {s : State}
    (loaded : ImageLoaded base s.mem) (running : s.status = .Running) (pc : s.pc = base)
    (readable : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (writable : s.mem.canWrite (s.readReg64 .x1) 8 = true)
    (disjoint : ∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) :
    ∃ final n, n ≤ 52 ∧ StepsN (program base) n s final ∧
      (∀ other, StepsN (program base) n s other → other = final) ∧
      Retires (program base) (callTrace base (s.readReg64 .x0) (s.readReg64 .x1)
        (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))) - 1)) s final ∧
      final.mem = s.mem.write64 (s.readReg64 .x1)
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))))) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧ ambient final = ambient s ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i) := by
  obtain ⟨final, run, output, status, ret, sp, state⟩ := invoke_effect base s readable writable
  obtain ⟨n, bound, steps⟩ := invoke_steps_bound run loaded running pc readable writable disjoint
  refine ⟨final, n, bound, steps, ?_, invoke_trace run loaded running pc readable writable disjoint,
    output, status, ret, sp, state, invoke_ambient run readable writable, ?_⟩
  · intro other otherSteps
    exact stepsN_deterministic base otherSteps steps
  · intro i not0 not2 not3
    exact invoke_register i not0 not2 not3 run readable writable

/-- Number of instructions evaluated by the fuelled loop, excluding the two
    entry instructions. The exhausted case performs no further instruction. -/
def loopInstructionCount (base : BitVec 64) : Nat → State → Nat
  | 0, _ => 0
  | fuel + 1, s =>
    if (s.readReg64 .x2).toNat < 128 then 5
    else 5 + loopInstructionCount base fuel (iteration base s)

theorem loopInstructionCount_bound (base : BitVec 64) (fuel : Nat) (s : State) :
    loopInstructionCount base fuel s ≤ 5 * fuel := by
  induction fuel generalizing s with
  | zero => simp [loopInstructionCount]
  | succ fuel ih =>
    simp only [loopInstructionCount]
    split
    · omega
    · have bound := ih (iteration base s)
      omega

theorem invoke_instruction_bound (base : BitVec 64) (s : State) :
    2 + loopInstructionCount base 10 s ≤ 52 := by
  have bound := loopInstructionCount_bound base 10 s
  omega

end Libp2p.VarintLength.ARM64
