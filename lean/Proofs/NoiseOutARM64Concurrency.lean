import Proofs.NoiseOutARM64Path

namespace Libp2p.NoiseOut.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  canRead_patch read64_patch write8_allPerm write64_commute_patch)

private theorem reads_patch (s : State) (a v : Word)
    (b : BitVec 8) (r : Reg)
    (apart : ∀ j : Fin 8, v + BitVec.ofNat 64 j.val ≠ a) :
    load (patchState s a b) r v = patchState (load s r v) a b := by
  unfold load
  change write (s.setMem (s.mem.write8 a b)) r ((s.mem.write8 a b).read64 v) =
    patchState (write s r (s.mem.read64 v)) a b
  rw [read64_patch _ _ _ _ apart]
  cases r <;> rfl

set_option linter.unusedVariables false in
private theorem stores_patch (s : State) (p a w : Word) (b : BitVec 8)
    (apart : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ a) :
    ((patchState s a b).setMem ((s.mem.write8 a b).write64 p w)).advancePC =
      patchState ((s.setMem (s.mem.write64 p w)).advancePC) a b := by
  rw [write64_commute_patch _ _ _ _ _ (fun j eq => apart j eq.symm)]
  rfl

private theorem site_patch (s : State) (site : Fin 17) (a : Word) (b : BitVec 8)
    (access : grant s instructions[site.val])
    (away : ∀ write p n, (observe s instructions[site.val]).2 = some (write, p, n) →
      ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    grant (patchState s a b) instructions[site.val] ∧
      observe (patchState s a b) instructions[site.val] = observe s instructions[site.val] ∧
      stepEffect (patchState s a b) site.val = patchState (stepEffect s site.val) a b := by
  obtain ⟨i, bound⟩ := site
  have choice : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases choice with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨(canRead_patch _ _ _ _ (away _ _ 8 rfl)).trans access,
      rfl, reads_patch s a _ b x3 (away _ _ 8 rfl)⟩
  · have disjoint : ∀ j : Fin 8, s.readReg64 .x1 + BitVec.ofNat 64 j.val ≠ a := by
      simpa [evalAddrMode] using away _ _ 8 rfl
    refine ⟨(canRead_patch _ _ _ _ (away _ _ 8 rfl)).trans access,
      rfl, reads_patch s a _ b x4 disjoint⟩
  · exact ⟨trivial, rfl, rfl⟩
  · exact ⟨trivial, rfl, rfl⟩
  · exact ⟨trivial, rfl, rfl⟩
  · refine ⟨trivial, rfl, ?_⟩
    change (if s.pstate.c && !s.pstate.z then (patchState s a b).setPC (s.pc + 40)
      else (patchState s a b).advancePC) = _
    unfold stepEffect
    split <;> rfl
  · exact ⟨trivial, rfl, rfl⟩
  · refine ⟨?_, rfl, stores_patch _ _ _ _ _ (away _ _ 8 rfl)⟩
    change (s.mem.write8 a b).canWrite (s.readReg64 .x0 + 152) 8 = true
    simpa only [Memory.canWrite, write8_allPerm] using access
  · exact ⟨(canRead_patch _ _ _ _ (away _ _ 8 rfl)).trans access,
      rfl, reads_patch s a _ b x5 (away _ _ 8 rfl)⟩
  · exact ⟨trivial, rfl, rfl⟩
  · refine ⟨trivial, rfl, ?_⟩
    change (if !s.pstate.z then (patchState s a b).setPC (s.pc + 8)
      else (patchState s a b).advancePC) = _
    unfold stepEffect
    split <;> rfl
  · refine ⟨?_, rfl, stores_patch _ _ _ _ _ (away _ _ 8 rfl)⟩
    change (s.mem.write8 a b).canWrite (s.readReg64 .x0 + 1624) 8 = true
    simpa only [Memory.canWrite, write8_allPerm] using access
  · have disjoint : ∀ j : Fin 8, s.readReg64 .x2 + BitVec.ofNat 64 j.val ≠ a := by
      simpa [evalAddrMode] using away _ _ 8 rfl
    refine ⟨?_, rfl, stores_patch _ _ _ _ _ disjoint⟩
    change (s.mem.write8 a b).canWrite (s.readReg64 .x2 + 0) 8 = true
    simpa only [Memory.canWrite, write8_allPerm] using access
  · exact ⟨trivial, rfl, rfl⟩
  · exact ⟨trivial, rfl, rfl⟩
  · exact ⟨trivial, rfl, rfl⟩
  · exact ⟨trivial, rfl, rfl⟩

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

private theorem patched_step {base : Word} {s t : State} {event : Access}
    (run : ObservedStep (program base) s t event)
    (a : Word) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ write p n, event.2 = some (write, p, n) → ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    ObservedStep (program base) (patchState s a b) (patchState t a b) event := by
  cases run with
  | @exec inst running fetched member access =>
    obtain ⟨i, bound, linked⟩ := List.mem_iff_getElem.mp member
    subst inst
    obtain ⟨allowed, eventSame, effectSame⟩ := site_patch s ⟨i, bound⟩ a b access data
    rw [instruction_effect base ⟨i, bound⟩ s access, ← effectSame,
      ← instruction_effect base ⟨i, bound⟩ (patchState s a b) allowed, ← eventSame]
    exact ObservedStep.exec running ((fetch_patch _ _ _ _ code).trans fetched) member allowed

private theorem retires_patch {base : Word} {s t : State} {trace : List Access}
    (run : Retires (program base) trace s t) (a : Word) (b : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ write p n, event.2 = some (write, p, n) →
      ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    Retires (program base) trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (patched_step one a b (code _ (by simp)) (data _ (by simp)))
      (ih (fun event member => code event (by simp [member]))
        (fun event member => data event (by simp [member])))

private theorem retires_patches {base : Word} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) (writes : List (Word × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ write p n, event.2 = some (write, p, n) →
      ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Retires (program base) events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    change Retires (program base) events (applyStateWrites (patchState s w.1 w.2) tail)
      (applyStateWrites (patchState t w.1 w.2) tail)
    apply ih (retires_patch run w.1 w.2 (code w (by simp)) (data w (by simp)))
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])

private theorem peers_before {base : Word} {s t : State} {events : List Access} {footprint : Word → Prop}
    (writes : List (Word × BitVec 8)) (away : ∀ w ∈ writes, ¬ footprint w.1)
    (run : Interleaves (program base) footprint events (applyStateWrites s writes) t) :
    Interleaves (program base) footprint events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    apply Interleaves.peer w.1 w.2 (away w (by simp))
    apply ih
    · intro z member; exact away z (by simp [member])
    · exact run

theorem retires_schedule {base : Word} {s t : State} {events : List Access} {footprint : Word → Prop}
    (run : Retires (program base) events s t)
    (slots : List (List (Word × BitVec 8))) (size : slots.length = events.length + 1)
    (away : ∀ w ∈ slots.flatten, ¬ footprint w.1)
    (code : ∀ event ∈ events, ∀ j : Fin 4, footprint (event.1 + BitVec.ofNat 64 j.val))
    (data : ∀ event ∈ events, ∀ write p n, event.2 = some (write, p, n) →
      ∀ i : Fin n, footprint (p + BitVec.ofNat 64 i.val)) :
    Interleaves (program base) footprint events s (applyStateWrites t slots.flatten) := by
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
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at away ⊢
        exact peers_before first away (.done _)
  | cons event rest ih =>
    cases run with
    | next one tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = rest.length + 1 := by simpa using size
        have firstAway : ∀ w ∈ first, ¬ footprint w.1 := by
          intro w member; exact away w (by simp [member])
        have laterAway : ∀ w ∈ later.flatten, ¬ footprint w.1 := by
          intro w member; exact away w (by simp [member])
        have replay := retires_patches (Retires.next one tail) first
          (fun w mem e full j eq => firstAway w mem (eq ▸ code e full j))
          (fun w mem e full wr p n same j eq => firstAway w mem (eq ▸ data e full wr p n same j))
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps later laterSize laterAway
            (fun e member => code e (by simp [member]))
            (fun e member => data e (by simp [member]))
          have combined := peers_before first firstAway (Interleaves.cpu firstStep scheduled)
          simpa [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.NoiseOut.ARM64
