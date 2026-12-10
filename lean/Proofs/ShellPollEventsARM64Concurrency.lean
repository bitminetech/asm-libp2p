import Proofs.ShellPollEventsARM64
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ShellPollEvents.ARM64

open Arm64
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  canRead_patch read64_patch write8_allPerm write64_commute_patch)

private theorem read_half_patch (mem : Memory) (field a : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 2, field + BitVec.ofNat 64 i.val ≠ a) :
    (mem.write8 a b).read16 field = mem.read16 field ∧
      (mem.write8 a b).canRead field 2 = mem.canRead field 2 := by
  have cell (i : Fin 2) : (mem.write8 a b).cells (field + BitVec.ofNat 64 i.val) =
      mem.cells (field + BitVec.ofNat 64 i.val) := by simp [Memory.write8, apart i]
  have lo := cell 0
  change (mem.write8 a b).cells (field + 0#64) = mem.cells (field + 0#64) at lo
  have hi := cell 1
  change (mem.write8 a b).cells (field + 1#64) = mem.cells (field + 1#64) at hi
  constructor
  · simp only [Memory.read16, Memory.read8]
    rw [lo, hi]
  · rw [BitVec.add_zero] at lo
    simp only [Memory.canRead, write8_allPerm, Memory.allNoLazyFree, Memory.isLazyFree,
      lo, hi]

set_option linter.unusedSimpArgs false in
private theorem instruction_patch (layout : Layout) (base : BitVec 64) (s : State)
    (a : BitVec 64) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions layout) (grant : accessGranted s inst)
    (apart : ∀ p n, (observe s inst).2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    (program layout base).evalInst inst (patchState s a b) =
      patchState ((program layout base).evalInst inst s) a b ∧
    accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl
  · have g : s.mem.canRead (s.readReg64 .x0) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    have d : ∀ i : Fin 8, s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ a := by
      simpa [observe, evalAddrMode] using apart _ 8 rfl
    have pg : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0) 8 = true :=
      (canRead_patch s.mem _ a b d).trans g
    refine ⟨?_, by simpa [accessGranted, evalAddrMode] using pg, rfl⟩
    rw [load_index layout base s g, load_index layout base _ pg]
    have same := read64_patch s.mem (s.readReg64 .x0) a b d
    change ((s.setMem (s.mem.write8 a b)).writeReg64 .x0
      ((s.mem.write8 a b).read64 (s.readReg64 .x0))).advancePC = _
    rw [same]
    rfl
  · rw [advance_address, advance_address]
    exact ⟨rfl, trivial, rfl⟩
  · let field := s.readReg64 .x1 + BitVec.ofNat 64 layout.reventsOffset
    have same := read_half_patch s.mem field a b (apart field 2 rfl)
    have g : s.mem.canRead field 2 = true := grant
    have pg : (patchState s a b).mem.canRead
      ((patchState s a b).readReg64 .x1 + BitVec.ofNat 64 layout.reventsOffset) 2 = true :=
      same.2.trans g
    refine ⟨?_, pg, rfl⟩
    rw [load_field layout base _ pg, load_field layout base s g]
    change ((s.setMem (s.mem.write8 a b)).writeReg64 .x0 (output ((s.mem.write8 a b).read16 field))).advancePC = _
    rw [same.1]
    rfl
  · have g : s.mem.canWrite (s.readReg64 .x2) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    have d : ∀ i : Fin 8, s.readReg64 .x2 + BitVec.ofNat 64 i.val ≠ a := by
      simpa [observe, evalAddrMode] using apart _ 8 rfl
    have pg : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x2) 8 = true := by
      change (s.mem.write8 a b).canWrite (s.readReg64 .x2) 8 = true
      simpa only [Memory.canWrite, write8_allPerm] using g
    refine ⟨?_, by simpa [accessGranted, evalAddrMode] using pg, rfl⟩
    rw [store_output layout base _ pg, store_output layout base s g]
    have swap := write64_commute_patch s.mem (s.readReg64 .x2) a (s.readReg64 .x0) b
      (fun i eq => d i eq.symm)
    change (s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x2) (s.readReg64 .x0))).advancePC = _
    rw [swap]
    rfl
  · rw [zero_status, zero_status]
    exact ⟨rfl, trivial, rfl⟩
  · rw [return_pc, return_pc]
    exact ⟨rfl, trivial, rfl⟩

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

private theorem patched_exec (layout : Layout) (base : BitVec 64) (s : State)
    (a : BitVec 64) (b : BitVec 8) (i : Instr)
    (running : s.status = .Running) (fetched : (program layout base).fetchMem s.mem s.pc = some i)
    (leaf : i ∈ instructions layout) (grant : accessGranted s i)
    (code : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n, (observe s i).2 = some (p, n) → ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a) :
    ObservedStep layout (program layout base) (patchState s a b)
      (patchState ((program layout base).evalInst i s) a b) (observe s i) := by
  obtain ⟨commute, allowed, eventSame⟩ := instruction_patch layout base s a b i leaf grant data
  rw [← commute, ← eventSame]
  have live : (patchState s a b).status = .Running := running
  exact @ObservedStep.exec layout (program layout base) (patchState s a b) i
    live ((fetch_patch (program layout base) s a b code).trans fetched) leaf allowed

theorem observed_patch {layout : Layout} {base : BitVec 64} {s t : State} {event : Access}
    (step : ObservedStep layout (program layout base) s t event) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    ObservedStep layout (program layout base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | @exec inst running fetched leaf grant =>
    exact patched_exec layout base s a b inst running fetched leaf grant code data

end

theorem retires_patch {layout : Layout} {base : BitVec 64} {s t : State} {trace : List Access}
    (run : Retires layout (program layout base) trace s t) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ a) :
    Retires layout (program layout base) trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (observed_patch one a b (code _ (by simp)) (data _ (by simp)))
      (ih (fun event member => code event (by simp [member]))
        (fun event member => data event (by simp [member])))

theorem retires_patches {layout : Layout} {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires layout (program layout base) events s t) (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Retires layout (program layout base) events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    change Retires layout (program layout base) events (applyStateWrites (patchState s w.1 w.2) tail)
      (applyStateWrites (patchState t w.1 w.2) tail)
    apply ih (retires_patch run w.1 w.2 (code w (by simp)) (data w (by simp)))
    · intro z member; exact code z (by simp [member])
    · intro z member; exact data z (by simp [member])

theorem peers_before {layout : Layout} {base : BitVec 64} {s t : State} {events : List Access}
    (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1)
    (run : Interleaves layout (program layout base) events (applyStateWrites s writes) t) :
    Interleaves layout (program layout base) events s t := by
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
theorem retires_schedule {layout : Layout} {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires layout (program layout base) events s t)
    (slots : List (List (BitVec 64 × BitVec 8))) (size : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p n, event.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1) :
    Interleaves layout (program layout base) events s (applyStateWrites t slots.flatten) := by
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
        have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ p n, e.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member; apply data w; simp [member]
        have laterCode : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member e eMember; apply code w <;> simp [member, eMember]
        have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ p n, e.2 = some (p, n) → ∀ i : Fin n, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member e eMember; apply data w <;> simp [member, eMember]
        have replay := retires_patches (Retires.next one tail) first firstCode firstData
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps later laterSize laterCode laterData
          have all := Interleaves.cpu firstStep scheduled
          have combined := peers_before first firstCode firstData all
          simpa [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.ShellPollEvents.ARM64
