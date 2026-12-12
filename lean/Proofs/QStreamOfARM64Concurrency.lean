import Proofs.QStreamOfARM64Steps
import Proofs.ShellSizeARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.QStreamOf.ARM64
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  canRead_patch read64_patch write8_allPerm write64_commute_patch)

private theorem read32_patch (m : Memory) (p a : Addr) (v : BitVec 8)
    (apart : ∀ j : Fin 4, p + BitVec.ofNat 64 j.val ≠ a) :
    (m.write8 a v).read32 p = m.read32 p := by
  have byte (j : Fin 4) : (m.write8 a v).cells (p + BitVec.ofNat 64 j.val) =
      m.cells (p + BitVec.ofNat 64 j.val) := by simp [Memory.write8, apart j]
  have h0 : (m.write8 a v).cells (p + 0#64) = m.cells (p + 0#64) := byte 0
  have h1 : (m.write8 a v).cells (p + 1#64) = m.cells (p + 1#64) := byte 1
  have h2 : (m.write8 a v).cells (p + 2#64) = m.cells (p + 2#64) := byte 2
  have h3 : (m.write8 a v).cells (p + 3#64) = m.cells (p + 3#64) := byte 3
  simp only [Memory.read32, Memory.read8, h0, h1, h2, h3]

private theorem can_read_patch (m : Memory) (a p : Addr) (b : BitVec 8) (n : Nat)
    (apart : ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    (m.write8 a b).canRead p n = m.canRead p n := by
  have lazy : (m.write8 a b).allNoLazyFree p n = m.allNoLazyFree p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      have first : p ≠ a := by simpa using apart 0
      have rest (j : Fin n) : p + 1#64 + BitVec.ofNat 64 j.val ≠ a := by
        have atNext := apart j.succ
        change p + BitVec.ofNat 64 (j.val + 1) ≠ a at atNext
        simpa only [show j.val + 1 = 1 + j.val from Nat.add_comm _ _, BitVec.ofNat_add, ← BitVec.add_assoc] using atNext
      have cell : (m.write8 a b).cells p = m.cells p := by simp [Memory.write8, first]
      simp only [Memory.allNoLazyFree, Memory.isLazyFree, cell, ih _ rest]
  simp only [Memory.canRead, write8_allPerm, lazy]

private theorem access_patch (s : State) (a : Addr) (b : BitVec 8) (i : Instr)
    (grant : accessGranted s i)
    (apart : ∀ direction p n, (observe s i).2 = some (direction, p, n) →
      ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) : accessGranted (patchState s a b) i := by
  cases i <;> try trivial
  case ldr w size signed r mode =>
    change (s.mem.write8 a b).canRead (evalAddrMode s mode).1 size.bytes = true
    rw [can_read_patch _ _ _ _ _ (apart false _ _ rfl)]
    exact grant
  case str size r mode =>
    change (s.mem.write8 a b).canWrite (evalAddrMode s mode).1 size.bytes = true
    simpa only [Memory.canWrite, write8_allPerm] using grant

private theorem effect_patch (s : State) (a : Addr) (b : BitVec 8) (i : Fin 23)
    (apart : ∀ direction p n, (observe s instructions[i.val]).2 = some (direction, p, n) →
      ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    effect i (patchState s a b) = patchState (effect i s) a b := by
  have l64 (r : Reg) (p : Addr) (ok : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ a) :
      load (patchState s a b) r p = patchState (load s r p) a b := by
    change write (s.setMem (s.mem.write8 a b)) r ((s.mem.write8 a b).read64 p) = _
    rw [read64_patch _ _ _ _ ok]
    rfl
  have l32 (r : Reg) (p : Addr) (ok : ∀ j : Fin 4, p + BitVec.ofNat 64 j.val ≠ a) :
      load32 (patchState s a b) r p = patchState (load32 s r p) a b := by
    change write (s.setMem (s.mem.write8 a b)) r (((s.mem.write8 a b).read32 p).setWidth 64) = _
    rw [read32_patch _ _ _ _ ok]
    rfl
  have branches (test : Bool) (delta : Addr) :
      branch (patchState s a b) test delta = patchState (branch s test delta) a b := by
    cases test <;> rfl
  obtain ⟨i, hi⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact l64 x1 _ (apart false _ _ rfl)
  · rfl
  · exact l64 x4 _ (apart false _ _ rfl)
  · rfl
  · exact branches s.pstate.c 60
  · exact l64 x5 _ (apart false _ _ rfl)
  · rfl
  · exact l32 x3 _ (apart false _ _ rfl)
  · rfl
  · exact branches s.pstate.c 40
  · exact l64 x4 _ (apart false _ _ rfl)
  · rfl
  · rfl
  · rfl
  · exact l32 x5 _ (apart false _ _ rfl)
  · exact branches _ 16
  · exact l64 x5 _ (apart false _ _ rfl)
  · rfl
  · exact branches s.pstate.z 8
  · rfl
  · change (s.setMem ((s.mem.write8 a b).write64 (s.readReg64 x2 + 0#64) (s.readReg64 x3))).advancePC = _
    have ok (j : Fin 8) : s.readReg64 x2 + 0#64 + BitVec.ofNat 64 j.val ≠ a := apart true _ _ rfl j
    rw [write64_commute_patch _ _ _ _ _ (fun j => (ok j).symm)]
    rfl
  · rfl
  · rfl

private theorem instruction_patch (base : Addr) (s : State)
    (a : Addr) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ direction p n, (observe s inst).2 = some (direction, p, n) →
      ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧
    accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
  obtain ⟨i, bound, atSite⟩ := List.mem_iff_getElem.mp leaf
  let index : Fin 23 := ⟨i, bound⟩
  have same : instructions[index.val] = inst := atSite
  rw [← same] at grant apart ⊢
  have valid := access_patch s a b _ grant apart
  refine ⟨?_, valid, ?_⟩
  · rw [instruction_effect base index _ valid, instruction_effect base index _ grant]
    exact effect_patch s a b index apart
  · generalize instructions[index.val] = operation
    cases operation <;> rfl

private theorem fetch_patch (p : Program) (s : State) (a : BitVec 64) (b : BitVec 8)
    (stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a) :
    p.fetchMem (patchState s a b).mem (patchState s a b).pc =
      p.fetchMem s.mem s.pc := by
  have cell (j : Fin 4) : (s.mem.write8 a b).cells (s.pc + BitVec.ofNat 64 j.val) =
      s.mem.cells (s.pc + BitVec.ofNat 64 j.val) := by simp [Memory.write8, stable j]
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (s.mem.write8 a b).cells (s.pc + 0#64) = s.mem.cells (s.pc + 0#64) at h0
  change (s.mem.write8 a b).cells (s.pc + 1#64) = s.mem.cells (s.pc + 1#64) at h1
  change (s.mem.write8 a b).cells (s.pc + 2#64) = s.mem.cells (s.pc + 2#64) at h2
  change (s.mem.write8 a b).cells (s.pc + 3#64) = s.mem.cells (s.pc + 3#64) at h3
  change p.fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, write8_allPerm, Memory.read32, Memory.read8,
    h0, h1, h2, h3]

section
attribute [local irreducible] Program.evalInst program

private theorem patched_exec (base : BitVec 64) (s : State)
    (a : BitVec 64) (b : BitVec 8) (i : Instr)
    (running : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some i)
    (leaf : i ∈ instructions) (grant : accessGranted s i)
    (code : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ direction p n, (observe s i).2 = some (direction, p, n) → ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    ObservedStep (program base) (patchState s a b)
      (patchState ((program base).evalInst i s) a b) (observe s i) := by
  obtain ⟨commute, allowed, eventSame⟩ := instruction_patch base s a b i leaf grant data
  rw [← commute, ← eventSame]
  have live : (patchState s a b).status = .Running := running
  exact @ObservedStep.exec (program base) (patchState s a b) i
    live ((fetch_patch (program base) s a b code).trans fetched) leaf allowed

theorem observed_patch {base : BitVec 64} {s t : State} {event : Access}
    (step : ObservedStep (program base) s t event) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ direction p n, event.2 = some (direction, p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    ObservedStep (program base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | @exec inst running fetched leaf grant =>
    exact patched_exec base s a b inst running fetched leaf grant code data

end

theorem retires_patch {base : BitVec 64} {s t : State} {trace : List Access}
    (run : Retires (program base) trace s t) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ direction p n, event.2 = some (direction, p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    Retires (program base) trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (observed_patch one a b (code _ (by simp)) (data _ (by simp)))
      (ih (fun event member => code event (by simp [member]))
        (fun event member => data event (by simp [member])))

theorem retires_patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ direction p n, event.2 = some (direction, p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Retires (program base) events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    change Retires (program base) events (applyStateWrites (patchState s w.1 w.2) tail)
      (applyStateWrites (patchState t w.1 w.2) tail)
    apply ih (retires_patch run w.1 w.2 (code w (by simp)) (data w (by simp)))
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])

theorem peers_before {base : BitVec 64} {s t : State} {events : List Access}
    (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ direction p n, event.2 = some (direction, p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1)
    (run : Interleaves (program base) events (applyStateWrites s writes) t) :
    Interleaves (program base) events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    apply Interleaves.peer w.1 w.2 (code w (by simp)) (data w (by simp))
    apply ih
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])
    · exact run

/-- Every finite selection of peer writes at instruction boundaries is
realized by actual fetched CPU steps with the same observations. -/
theorem retires_schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ direction p n, event.2 = some (direction, p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Interleaves (program base) events s (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => simp at size
      | cons first tail =>
        have tailNil : tail = [] := by
          cases tail with
          | nil => rfl
          | cons x xs => simp at size
        subst tail
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        apply peers_before first
        · intro w member event impossible; cases impossible
        · intro w member event impossible; cases impossible
        · exact .done _
  | cons event rest ih =>
    cases run with
    | next one tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = rest.length + 1 := by simpa using size
        have firstCode : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member; apply code w; simp [member]
        have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ direction p n, e.2 = some (direction, p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member; apply data w; simp [member]
        have laterCode : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member e eMember; apply code w <;> simp [member, eMember]
        have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ direction p n, e.2 = some (direction, p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member e eMember; apply data w <;> simp [member, eMember]
        have replay := retires_patches (Retires.next one tail) first firstCode firstData
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps later laterSize laterCode laterData
          have all := Interleaves.cpu firstStep scheduled
          have combined := peers_before first firstCode firstData all
          simpa [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.QStreamOf.ARM64
