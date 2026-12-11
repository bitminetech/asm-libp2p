import Proofs.SlotARM64
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.Slot.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch write8_allPerm write64_commute_patch)

private theorem preservedLazyFree (m : Memory) (p a : Val) (b : BitVec 8) (n : Nat)
    (apart : ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    (m.write8 a b).allNoLazyFree p n = m.allNoLazyFree p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : p ≠ a := by
      have h := apart (0 : Fin (n + 1))
      change p + 0#64 ≠ a at h
      rwa [BitVec.add_zero] at h
    have cell : (m.write8 a b).isLazyFree p = m.isLazyFree p := by
      simp [Memory.isLazyFree, Memory.write8, head]
    have rest : ∀ i : Fin n, p + 1#64 + BitVec.ofNat 64 i.val ≠ a := by
      intro i
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact apart ⟨1 + i.val, by omega⟩
    simp only [Memory.allNoLazyFree, cell, ih _ rest]

private theorem permitted_patch (s : State) (a : Val) (b : BitVec 8) (inst : Instr)
    (grant : permitted s inst)
    (apart : ∀ p n write, (observation s inst).2 = some (p, n, write) →
      ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    permitted (patchState s a b) inst := by
  cases inst <;> try exact True.intro
  case ldr width memWidth signed dst mode =>
    have address : (evalAddrMode (patchState s a b) mode).1 = (evalAddrMode s mode).1 := by
      cases mode <;> rfl
    change (patchState s a b).mem.canRead (evalAddrMode (patchState s a b) mode).1 memWidth.bytes = true
    rw [address]
    have stable := apart (evalAddrMode s mode).1 memWidth.bytes false rfl
    change (s.mem.write8 a b).canRead (evalAddrMode s mode).1 memWidth.bytes = true
    rw [Memory.canRead, write8_allPerm, preservedLazyFree _ _ _ _ _ stable]
    exact grant
  case str width src mode =>
    have address : (evalAddrMode (patchState s a b) mode).1 = (evalAddrMode s mode).1 := by
      cases mode <;> rfl
    change (patchState s a b).mem.canWrite (evalAddrMode (patchState s a b) mode).1 width.bytes = true
    rw [address]
    change (s.mem.write8 a b).canWrite (evalAddrMode s mode).1 width.bytes = true
    rw [Memory.canWrite, write8_allPerm]
    exact grant

private theorem load_commutes (s : State) (reg : Reg) (p a : Val) (b : BitVec 8)
    (apart : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    load (patchState s a b) reg p = patchState (load s reg p) a b := by
  unfold load
  change ((s.setMem (s.mem.write8 a b)).writeReg64 reg ((s.mem.write8 a b).read64 p)).advancePC = _
  rw [read64_patch s.mem p a b apart]
  rfl

private theorem store_commutes (s : State) (p v a : Val) (b : BitVec 8)
    (apart : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    store (patchState s a b) p v = patchState (store s p v) a b := by
  change (s.setMem ((s.mem.write8 a b).write64 p v)).advancePC = _
  rw [write64_commute_patch s.mem p a v b (fun i eq => apart i eq.symm)]
  rfl

private theorem effect_patch (s : State) (i : Fin 19) (a : Val) (b : BitVec 8)
    (apart : ∀ p n write, (observation s instructions[i.val]).2 = some (p, n, write) →
      ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    effect i (patchState s a b) = patchState (effect i s) a b := by
  obtain ⟨i, bound⟩ := i
  have atSite : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨
      i = 16 ∨ i = 17 ∨ i = 18 := by omega
  rcases atSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply load_commutes s x4 (s.readReg64 x2) a b
    have same := apart (s.readReg64 x2 + 0#64) 8 false rfl
    rw [BitVec.add_zero] at same
    exact same
  · rfl
  · apply load_commutes s x6 (s.readReg64 .x1 + 8#64) a b
    exact apart (s.readReg64 .x1 + 8#64) 8 false rfl
  · rfl
  · rfl
  · change (if s.pstate.c then _ else _) =
      patchState (if s.pstate.c then s.setPC (s.pc + 44) else s.advancePC) a b
    split <;> rfl
  · apply load_commutes s x6 (s.readReg64 .x1 + 16#64) a b
    exact apart (s.readReg64 .x1 + 16#64) 8 false rfl
  · apply load_commutes s x8 (s.readReg64 .x1) a b
    have same := apart (s.readReg64 .x1 + 0#64) 8 false rfl
    rw [BitVec.add_zero] at same
    exact same
  · rfl
  · apply load_commutes s x6 (s.readReg64 .x0 + s.readReg64 x5) a b
    apply apart (s.readReg64 .x0 + s.readReg64 x5) 8 false
    change some ((evalAddrMode s (.RegOffset .x0 x5 .UXTX 0)).1, 8, false) = _
    simp [evalAddrMode, extendVal]
  · rfl
  · rfl
  · change (if !s.pstate.z then _ else _) =
      patchState (if !s.pstate.z then s.setPC (s.pc + 16) else s.advancePC) a b
    split <;> rfl
  · rfl
  · change (if s.readReg64 x6 = 0 then _ else _) =
      patchState (if s.readReg64 x6 = 0 then s.setPC (s.pc + 8) else s.advancePC) a b
    split <;> rfl
  · rfl
  · apply store_commutes s (s.readReg64 x3) (s.readReg64 x7) a b
    have same := apart (s.readReg64 x3 + 0#64) 8 true rfl
    rw [BitVec.add_zero] at same
    exact same
  · rfl
  · rfl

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


theorem observed_patch {base : Val} {s t : State} {event : Access}
    (step : ObservedStep base s t event) (a : Val) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n write, event.2 = some (p, n, write) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    ObservedStep base (patchState s a b) (patchState t a b) event := by
  cases step with
  | exec i running fetched grant =>
    have live : (patchState s a b).status = .Running := running
    have next := ObservedStep.exec i live ((fetch_patch (program base) s a b code).trans fetched)
      (permitted_patch s a b _ grant data)
    rw [instruction_effect base i _ (permitted_patch s a b _ grant data), effect_patch s i a b data,
      ← instruction_effect base i s grant] at next
    have eventSame : observation (patchState s a b) instructions[i.val] = observation s instructions[i.val] := by
      unfold observation
      generalize instructions[i.val] = inst
      cases inst <;> rfl
    rwa [eventSame] at next

theorem retires_patch {base : BitVec 64} {s t : State} {trace : List Access}
    (run : Retires base trace s t) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ p n write, event.2 = some (p, n, write) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    Retires base trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (observed_patch one a b (code _ (by simp)) (data _ (by simp)))
      (ih (fun event member => code event (by simp [member]))
        (fun event member => data event (by simp [member])))

theorem retires_patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n write, event.2 = some (p, n, write) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Retires base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    change Retires base events (applyStateWrites (patchState s w.1 w.2) tail)
      (applyStateWrites (patchState t w.1 w.2) tail)
    apply ih (retires_patch run w.1 w.2 (code w (by simp)) (data w (by simp)))
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])

theorem peers_before {base : BitVec 64} {s t : State} {events : List Access}
    (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n write, event.2 = some (p, n, write) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1)
    (run : Interleaves base events (applyStateWrites s writes) t) :
    Interleaves base events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    apply Interleaves.peer w.1 w.2
    apply ih
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])
    · exact run

/-- Every finite selection of peer writes at instruction boundaries is
realized by actual fetched CPU steps with the same observations. -/
theorem retires_schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p n write, event.2 = some (p, n, write) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Interleaves base events s (applyStateWrites t slots.flatten) := by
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
        have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ p n write, e.2 = some (p, n, write) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member; apply data w; simp [member]
        have laterCode : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member e eMember; apply code w <;> simp [member, eMember]
        have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ p n write, e.2 = some (p, n, write) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member e eMember; apply data w <;> simp [member, eMember]
        have replay := retires_patches (Retires.next one tail) first firstCode firstData
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps later laterSize laterCode laterData
          have all := Interleaves.cpu firstStep scheduled
          have combined := peers_before first firstCode firstData all
          simpa [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.Slot.ARM64
