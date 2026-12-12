import Proofs.IdLessARM64Steps
import Proofs.ShellSizeARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.IdLess.ARM64
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4000

open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  canRead_patch read64_patch write8_allPerm write64_commute_patch)

private theorem allNoLazyFree_patch (m : Memory) (p a : Addr) (b : BitVec 8) (n : Nat)
    (apart : ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    (m.write8 a b).allNoLazyFree p n = m.allNoLazyFree p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have head : p ≠ a := by simpa using apart 0
    have tail (j : Fin n) : p + 1#64 + BitVec.ofNat 64 j.val ≠ a := by
      have q := apart j.succ
      rw [BitVec.add_assoc, BitVec.add_comm (1#64)]
      simpa only [Fin.val_succ, BitVec.ofNat_add] using q
    have first : (m.write8 a b).isLazyFree p = m.isLazyFree p := by
      simp [Memory.isLazyFree, Memory.write8, head]
    have rest := ih (p + 1#64) tail
    simp only [Memory.allNoLazyFree, first]
    rw [rest]

private theorem read_grant (m : Memory) (p a : Addr) (b : BitVec 8) (n : Nat)
    (apart : ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a)
    (grant : m.canRead p n = true) : (m.write8 a b).canRead p n = true := by
  simpa only [Memory.canRead, write8_allPerm, allNoLazyFree_patch _ _ _ _ _ apart] using grant

private theorem address_patch (s : State) (a : Addr) (b : BitVec 8) (mode : AddrMode) :
    evalAddrMode (patchState s a b) mode = evalAddrMode s mode := by
  cases mode <;> rfl

private theorem indexed_patch (base : Addr) (s : State)
    (a : Addr) (b : BitVec 8) (i : Fin 21)
    (grant : accessGranted s instructions[i.val])
    (apart : ∀ direction p n, (observe s instructions[i.val]).2 = some (direction, p, n) →
      ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst instructions[i.val] (patchState s a b) =
      patchState ((program base).evalInst instructions[i.val] s) a b ∧
    accessGranted (patchState s a b) instructions[i.val] ∧ observe (patchState s a b) instructions[i.val] = observe s instructions[i.val] := by

  have allowed : accessGranted (patchState s a b) instructions[i.val] := by
    generalize instructions[i.val] = ins at grant apart ⊢
    cases ins <;> simp only [accessGranted] at grant ⊢
    all_goals try exact True.intro
    case ldr _ width _ _ mode =>
      rw [address_patch]
      exact read_grant _ _ _ _ _ (apart false _ _ rfl) grant
    case str width _ mode =>
      rw [address_patch]
      change (s.mem.write8 a b).canWrite (evalAddrMode s mode).1 width.bytes = true
      simpa only [Memory.canWrite, write8_allPerm] using grant
  refine ⟨?_, allowed, ?_⟩
  · rw [instruction_effect base i _ allowed, instruction_effect base i s grant]
    obtain ⟨n, fit⟩ := i
    have casesN : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 := by omega
    rcases casesN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change write (patchState s a b) x1 ((s.mem.write8 a b).read64 (s.readReg64 x1 + 0#64)) = _
      rw [read64_patch s.mem (s.readReg64 x1 + 0#64) a b (apart false _ _ rfl)]
      rfl
    · change write (patchState s a b) x3 ((s.mem.write8 a b).read64 (s.readReg64 x3 + 0#64)) = _
      rw [read64_patch s.mem (s.readReg64 x3 + 0#64) a b (apart false _ _ rfl)]
      rfl
    · rfl
    · rfl
    · change write (patchState s a b) x4
          (if !s.pstate.c then s.readReg64 x1 else s.readReg64 x3) = _
      rfl
    · change (if s.readReg64 x4 == 0 then (patchState s a b).setPC (s.pc + 32#64)
          else (patchState s a b).advancePC) =
        patchState (if s.readReg64 x4 == 0 then s.setPC (s.pc + 32#64) else s.advancePC) a b
      split <;> rfl
    · have away : s.readReg64 .x0 ≠ a := by simpa using apart false _ _ rfl (0 : Fin 1)
      change write ((patchState s a b).writeReg64 .x0 (s.readReg64 .x0 + 1)) x5
        (((s.mem.write8 a b).read8 (s.readReg64 .x0)).setWidth 64) = _
      have same : (s.mem.write8 a b).read8 (s.readReg64 .x0) = s.mem.read8 (s.readReg64 .x0) := by
        simp [Memory.write8, Memory.read8, away]
      rw [same]
      rfl
    · have away : s.readReg64 x2 ≠ a := by simpa using apart false _ _ rfl (0 : Fin 1)
      change write ((patchState s a b).writeReg64 x2 (s.readReg64 x2 + 1)) x6
        (((s.mem.write8 a b).read8 (s.readReg64 x2)).setWidth 64) = _
      have same : (s.mem.write8 a b).read8 (s.readReg64 x2) = s.mem.read8 (s.readReg64 x2) := by
        simp [Memory.write8, Memory.read8, away]
      rw [same]
      rfl
    · rfl
    · change (if !s.pstate.c then (patchState s a b).setPC (s.pc + 32#64)
          else (patchState s a b).advancePC) =
        patchState (if !s.pstate.c then s.setPC (s.pc + 32#64) else s.advancePC) a b
      split <;> rfl
    · change (if s.pstate.c && !s.pstate.z then (patchState s a b).setPC (s.pc + 20#64)
          else (patchState s a b).advancePC) =
        patchState (if s.pstate.c && !s.pstate.z then s.setPC (s.pc + 20#64) else s.advancePC) a b
      split <;> rfl
    · rfl
    · rfl
    · rfl
    · change (if !s.pstate.c then (patchState s a b).setPC (s.pc + 12#64)
          else (patchState s a b).advancePC) =
        patchState (if !s.pstate.c then s.setPC (s.pc + 12#64) else s.advancePC) a b
      split <;> rfl
    · rfl
    · rfl
    · rfl
    · change ((patchState s a b).setMem
          ((s.mem.write8 a b).write64 (s.readReg64 x7) (s.readReg64 x5))).advancePC = _
      rw [write64_commute_patch s.mem (s.readReg64 x7) a (s.readReg64 x5) b
        (fun i => by
          have h := ((apart true _ _ rfl) i).symm
          change a ≠ s.readReg64 x7 + 0#64 + BitVec.ofNat 64 i.val at h
          simpa only [BitVec.add_zero] using h)]
      rfl
    · rfl
    · rfl
  · generalize instructions[i.val] = ins
    cases ins <;> rfl

private theorem instruction_patch (base : Addr) (s : State)
    (a : Addr) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ direction p n, (observe s inst).2 = some (direction, p, n) →
      ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧
    accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
  obtain ⟨n, member, same⟩ := List.mem_iff_getElem.mp leaf
  let i : Fin 21 := ⟨n, member⟩
  change instructions[i.val] = inst at same
  subst inst
  exact indexed_patch base s a b i grant apart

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

end Libp2p.IdLess.ARM64
