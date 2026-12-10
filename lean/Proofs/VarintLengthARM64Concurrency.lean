import Proofs.VarintLengthARM64
import Requirements.VarintLengthARM64Equal
namespace Libp2p.VarintLength.ARM64
open Arm64
/-- Independent byte stores commute (adapted from asm-discv5). -/
theorem write8_commute (m : Memory) (a b : BitVec 64) (left right : BitVec 8) (disjoint : a ≠ b) :
    (m.write8 a left).write8 b right = (m.write8 b right).write8 a left := by
  ext p
  by_cases x : p = a
  · subst p
    simp [Memory.write8, Memory.rawPerm, disjoint]
  · by_cases y : p = b
    · subst p
      simp [Memory.write8, Memory.rawPerm, disjoint.symm]
    · simp [Memory.write8, x, y]

theorem write64_commute_patch (m : Memory) (p a : BitVec 64) (v : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 8, a ≠ p + BitVec.ofNat 64 i.val) :
    (m.write8 a b).write64 p v = (m.write64 p v).write8 a b := by
  have h0 := apart 0
  change a ≠ p + 0#64 at h0
  have h1 := apart 1
  change a ≠ p + 1#64 at h1
  have h2 := apart 2
  change a ≠ p + 2#64 at h2
  have h3 := apart 3
  change a ≠ p + 3#64 at h3
  have h4 := apart 4
  change a ≠ p + 4#64 at h4
  have h5 := apart 5
  change a ≠ p + 5#64 at h5
  have h6 := apart 6
  change a ≠ p + 6#64 at h6
  have h7 := apart 7
  change a ≠ p + 7#64 at h7
  simp only [Memory.write64, write8_commute _ a (p + 0#64) b _ h0,
    write8_commute _ a (p + 1#64) b _ h1,
    write8_commute _ a (p + 2#64) b _ h2,
    write8_commute _ a (p + 3#64) b _ h3,
    write8_commute _ a (p + 4#64) b _ h4,
    write8_commute _ a (p + 5#64) b _ h5,
    write8_commute _ a (p + 6#64) b _ h6,
    write8_commute _ a (p + 7#64) b _ h7]

theorem read64_patch (m : Memory) (p a : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    (m.write8 a b).read64 p = m.read64 p := by
  have cell (i : Fin 8) : (m.write8 a b).cells (p + BitVec.ofNat 64 i.val) =
      m.cells (p + BitVec.ofNat 64 i.val) := by simp [Memory.write8, apart i]
  have h0 := cell 0
  change (m.write8 a b).cells (p + 0#64) = m.cells (p + 0#64) at h0
  have h1 := cell 1
  change (m.write8 a b).cells (p + 1#64) = m.cells (p + 1#64) at h1
  have h2 := cell 2
  change (m.write8 a b).cells (p + 2#64) = m.cells (p + 2#64) at h2
  have h3 := cell 3
  change (m.write8 a b).cells (p + 3#64) = m.cells (p + 3#64) at h3
  have h4 := cell 4
  change (m.write8 a b).cells (p + 4#64) = m.cells (p + 4#64) at h4
  have h5 := cell 5
  change (m.write8 a b).cells (p + 5#64) = m.cells (p + 5#64) at h5
  have h6 := cell 6
  change (m.write8 a b).cells (p + 6#64) = m.cells (p + 6#64) at h6
  have h7 := cell 7
  change (m.write8 a b).cells (p + 7#64) = m.cells (p + 7#64) at h7
  simp only [Memory.read64, Memory.read8]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
/-- The portable eight-byte little-endian output decodes to the stored word. -/
theorem read64_after_write64 (m : Memory) (a v : BitVec 64) :
    (m.write64 a v).read64 a = v := by
  simp [Memory.write64, Memory.write8, Memory.read64, Memory.read8]
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem canRead_patch (m : Memory) (p a : BitVec 64) (b : BitVec 8)
    (apart : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    (m.write8 a b).canRead p 8 = m.canRead p 8 := by
  have cell (i : Fin 8) : (m.write8 a b).cells (p + BitVec.ofNat 64 i.val) =
      m.cells (p + BitVec.ofNat 64 i.val) := by simp [Memory.write8, apart i]
  have h0 := cell 0
  change (m.write8 a b).cells (p + 0#64) = m.cells (p + 0#64) at h0
  have h1 := cell 1
  change (m.write8 a b).cells (p + 1#64) = m.cells (p + 1#64) at h1
  have h2 := cell 2
  change (m.write8 a b).cells (p + 2#64) = m.cells (p + 2#64) at h2
  have h3 := cell 3
  change (m.write8 a b).cells (p + 3#64) = m.cells (p + 3#64) at h3
  have h4 := cell 4
  change (m.write8 a b).cells (p + 4#64) = m.cells (p + 4#64) at h4
  have h5 := cell 5
  change (m.write8 a b).cells (p + 5#64) = m.cells (p + 5#64) at h5
  have h6 := cell 6
  change (m.write8 a b).cells (p + 6#64) = m.cells (p + 6#64) at h6
  have h7 := cell 7
  change (m.write8 a b).cells (p + 7#64) = m.cells (p + 7#64) at h7
  simp only [BitVec.add_zero] at h0
  simp [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, Memory.perm, Memory.isLazyFree,
    BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7]


theorem write8_perm (m : Memory) (p a : BitVec 64) (b : BitVec 8) :
    (m.write8 p b).perm a = m.perm a := by
  by_cases eq : a = p
  · subst a
    simp only [Memory.perm, Memory.write8, Memory.rawPerm]
    cases m.cells p with
    | none => rfl
    | some cell =>
      obtain ⟨permission, byte⟩ := cell
      cases permission <;> rfl
  · simp [Memory.perm, Memory.rawPerm, Memory.write8, eq]

theorem write8_allPerm (m : Memory) (a p : BitVec 64) (b : BitVec 8)
    (perm : Option Perm → Bool) (n : Nat) :
    (m.write8 a b).allPerm perm p n = m.allPerm perm p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, write8_perm, ih]

theorem fetch_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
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
  change (program base).fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, write8_allPerm, Memory.read32, Memory.read8,
    h0, h1, h2, h3]

theorem patch_setPC (s : State) (a pc : BitVec 64) (b : BitVec 8) :
    (patchState s a b).setPC pc = patchState (s.setPC pc) a b := rfl

set_option maxRecDepth 4096 in
/-- Every leaf instruction commutes with a disjoint peer byte store. -/
theorem exec_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ p, (observe s inst).2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst inst (patchState s a b) = patchState ((program base).evalInst inst s) a b := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change (program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false .x2 (.Offset .x0 0)) s) a b
    have readable : s.mem.canRead (s.readReg64 .x0) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    have separate : ∀ i : Fin 8, s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ a := by
      apply apart (s.readReg64 .x0)
      simp [observe, evalAddrMode]
    have readablePatch : (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0) 8 = true := by
      change (s.mem.write8 a b).canRead (s.readReg64 .x0) 8 = true
      rw [canRead_patch _ _ _ _ separate]
      exact readable
    rw [load_effect _ _ readablePatch, load_effect _ _ readable]
    have same := read64_patch s.mem (s.readReg64 .x0) a b separate
    change ((s.setMem (s.mem.write8 a b)).writeReg64 .x2 ((s.mem.write8 a b).read64 (s.readReg64 .x0))).advancePC = _
    rw [same]
    rfl
  · rfl
  · rfl
  · change (if !s.pstate.c then (patchState s a b).setPC (s.pc + 16) else (patchState s a b).advancePC) = _
    change (if !s.pstate.c then (patchState s a b).setPC (s.pc + 16) else (patchState s a b).advancePC) =
      patchState (if !s.pstate.c then s.setPC (s.pc + 16) else s.advancePC) a b
    split <;> rfl
  · rfl
  · rfl
  · change (program base).evalInst (.b 0xfffffffffffffff0) (patchState s a b) = _
    rw [jump_effect, jump_effect]
    exact patch_setPC s a _ b
  · change (program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 .x3 (.Offset .x1 0)) s) a b
    have writable : s.mem.canWrite (s.readReg64 .x1) 8 = true := by simpa [accessGranted, evalAddrMode] using grant
    have writablePatch : (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x1) 8 = true := by
      change (s.mem.write8 a b).canWrite (s.readReg64 .x1) 8 = true
      simpa [Memory.canWrite, write8_allPerm] using writable
    have separate : ∀ i : Fin 8, a ≠ s.readReg64 .x1 + BitVec.ofNat 64 i.val := by
      intro i eq
      have h := apart (s.readReg64 .x1) (by simp [observe, evalAddrMode]) i
      exact h eq.symm
    rw [store_effect _ _ writablePatch, store_effect _ _ writable]
    have commutes := write64_commute_patch s.mem (s.readReg64 .x1) a (s.readReg64 .x3) b separate
    change ((s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x1) (s.readReg64 .x3))).advancePC) = _
    rw [commutes]
    rfl
  · rfl
  · rfl

theorem grant_patch (s : State) (a : BitVec 64) (b : BitVec 8) (inst : Instr)
    (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ p, (observe s inst).2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    accessGranted (patchState s a b) inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have separate : ∀ i : Fin 8, s.readReg64 .x0 + BitVec.ofNat 64 i.val ≠ a := by
      apply apart (s.readReg64 .x0)
      simp [observe, evalAddrMode]
    have accessible : (s.mem.write8 a b).canRead (s.readReg64 .x0) 8 = true := by
      rw [canRead_patch _ _ _ _ separate]
      simpa [accessGranted, evalAddrMode] using grant
    change (s.mem.write8 a b).canRead (s.readReg64 .x0 + 0) 8 = true
    simpa using accessible
  all_goals try trivial
  · change (s.mem.write8 a b).canWrite (s.readReg64 .x1 + 0) 8 = true
    simpa [Memory.canWrite, write8_allPerm, accessGranted, evalAddrMode] using grant

theorem observed_patch {base : BitVec 64} {s t : State} {event : Access}
    (step : ObservedStep (program base) s t event) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    ObservedStep (program base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | exec running fetched leaf grant =>
    have stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a := code
    have fetchedPatch : (program base).fetchMem (patchState s a b).mem (patchState s a b).pc = some _ :=
      (fetch_patch base s a b stable).trans fetched
    have allowed := grant_patch s a b _ leaf grant data
    have commute := exec_patch base s a b _ leaf grant data
    rw [← commute]
    change ObservedStep (program base) (patchState s a b)
      ((program base).evalInst _ (patchState s a b)) (observe (patchState s a b) _)
    exact .exec running fetchedPatch leaf allowed

/-- Every peer byte store outside the fetched code and data footprint can be
moved across the full actual fetched execution, preserving its trace. -/
theorem retires_patch {base : BitVec 64} {s t : State} {trace : List Access}
    (run : Retires (program base) trace s t) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ trace, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ trace, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    Retires (program base) trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one rest ih =>
    exact .next (observed_patch one a b (code _ (by simp)) (data _ (by simp)))
      (ih (fun event member => code event (by simp [member]))
        (fun event member => data event (by simp [member])))

theorem Retires.toInterleaves {p : Program} {s t : State} {trace : List Access}
    (run : Retires p trace s t) : Interleaves p trace s t := by
  induction run with
  | done => exact .done _
  | next one rest ih => exact .cpu one ih

/-- Insert a disjoint peer store at any chosen instruction boundary in the
actual fetched execution; all subsequent accesses and observations agree. -/
theorem retires_insert_peer {base : BitVec 64} {s mid t : State} {before after : List Access}
    (frontRun : Retires (program base) before s mid) (tailRun : Retires (program base) after mid t)
    (a : BitVec 64) (b : BitVec 8)
    (code : ∀ event ∈ after, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ event ∈ after, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    Interleaves (program base) (before ++ after) s (patchState t a b) := by
  induction frontRun with
  | done =>
    exact .peer a b code data (retires_patch tailRun a b code data).toInterleaves
  | next one rest ih => exact .cpu one (ih tailRun)

theorem applyStateWrites_append (s : State) (left right : List (BitVec 64 × BitVec 8)) :
    applyStateWrites s (left ++ right) = applyStateWrites (applyStateWrites s left) right := by
  simp [applyStateWrites, List.foldl_append]

theorem retires_patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires (program base) events s t) (writes : List (BitVec 64 × BitVec 8))
    (code : ∀ w ∈ writes, ∀ event ∈ events, ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ w.1)
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1) :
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
    (data : ∀ w ∈ writes, ∀ event ∈ events, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1)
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
    (data : ∀ w ∈ slots.flatten, ∀ event ∈ events, ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1) :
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
        have firstData : ∀ w ∈ first, ∀ e ∈ event :: rest, ∀ p, e.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member; apply data w; simp [member]
        have laterCode : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ j : Fin 4, e.1 + BitVec.ofNat 64 j.val ≠ w.1 := by
          intro w member e eMember; apply code w <;> simp [member, eMember]
        have laterData : ∀ w ∈ later.flatten, ∀ e ∈ rest, ∀ p, e.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1 := by
          intro w member e eMember; apply data w <;> simp [member, eMember]
        have replay := retires_patches (Retires.next one tail) first firstCode firstData
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps later laterSize laterCode laterData
          have all := Interleaves.cpu firstStep scheduled
          have combined := peers_before first firstCode firstData all
          simpa [List.flatten_cons, applyStateWrites_append] using combined

/-- Disjoint outputs commute, including their permission metadata. -/
theorem write64_commute (m : Memory) (p q : BitVec 64) (v w : BitVec 64)
    (apart : ∀ i j : Fin 8, q + BitVec.ofNat 64 i.val ≠ p + BitVec.ofNat 64 j.val) :
    (m.write64 p v).write64 q w = (m.write64 q w).write64 p v := by
  have h0 : ∀ j : Fin 8, q + 0#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 0
  have h1 : ∀ j : Fin 8, q + 1#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 1
  have h2 : ∀ j : Fin 8, q + 2#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 2
  have h3 : ∀ j : Fin 8, q + 3#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 3
  have h4 : ∀ j : Fin 8, q + 4#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 4
  have h5 : ∀ j : Fin 8, q + 5#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 5
  have h6 : ∀ j : Fin 8, q + 6#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 6
  have h7 : ∀ j : Fin 8, q + 7#64 ≠ p + BitVec.ofNat 64 j.val := by simpa using apart 7
  change ((((((((m.write64 p v).write8 (q + 0#64) (w.extractLsb' 0 8)).write8 (q + 1#64) (w.extractLsb' 8 8)).write8 (q + 2#64) (w.extractLsb' 16 8)).write8 (q + 3#64) (w.extractLsb' 24 8)).write8 (q + 4#64) (w.extractLsb' 32 8)).write8 (q + 5#64) (w.extractLsb' 40 8)).write8 (q + 6#64) (w.extractLsb' 48 8)).write8 (q + 7#64) (w.extractLsb' 56 8) = (((((((((m).write8 (q + 0#64) (w.extractLsb' 0 8)).write8 (q + 1#64) (w.extractLsb' 8 8)).write8 (q + 2#64) (w.extractLsb' 16 8)).write8 (q + 3#64) (w.extractLsb' 24 8)).write8 (q + 4#64) (w.extractLsb' 32 8)).write8 (q + 5#64) (w.extractLsb' 40 8)).write8 (q + 6#64) (w.extractLsb' 48 8)).write8 (q + 7#64) (w.extractLsb' 56 8)).write64 p v
  simp only [← write64_commute_patch _ p (q + 0#64) v _ h0,
    ← write64_commute_patch _ p (q + 1#64) v _ h1,
    ← write64_commute_patch _ p (q + 2#64) v _ h2,
    ← write64_commute_patch _ p (q + 3#64) v _ h3,
    ← write64_commute_patch _ p (q + 4#64) v _ h4,
    ← write64_commute_patch _ p (q + 5#64) v _ h5,
    ← write64_commute_patch _ p (q + 6#64) v _ h6,
    ← write64_commute_patch _ p (q + 7#64) v _ h7]

/-- A disjoint eight-byte peer output leaves the input value unchanged. -/
theorem read64_write64_disjoint (m : Memory) (p q : BitVec 64) (v : BitVec 64)
    (apart : ∀ i j : Fin 8, p + BitVec.ofNat 64 i.val ≠ q + BitVec.ofNat 64 j.val) :
    (m.write64 q v).read64 p = m.read64 p := by
  have h0 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 0#64 := by
    intro j
    simpa using apart j 0
  have h1 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 1#64 := by
    intro j
    simpa using apart j 1
  have h2 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 2#64 := by
    intro j
    simpa using apart j 2
  have h3 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 3#64 := by
    intro j
    simpa using apart j 3
  have h4 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 4#64 := by
    intro j
    simpa using apart j 4
  have h5 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 5#64 := by
    intro j
    simpa using apart j 5
  have h6 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 6#64 := by
    intro j
    simpa using apart j 6
  have h7 : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ q + 7#64 := by
    intro j
    simpa using apart j 7
  simp only [Memory.write64, read64_patch _ p (q + 0#64) _ h0,
    read64_patch _ p (q + 1#64) _ h1,
    read64_patch _ p (q + 2#64) _ h2,
    read64_patch _ p (q + 3#64) _ h3,
    read64_patch _ p (q + 4#64) _ h4,
    read64_patch _ p (q + 5#64) _ h5,
    read64_patch _ p (q + 6#64) _ h6,
    read64_patch _ p (q + 7#64) _ h7]

/-- Any finite schedule of peer stores outside the output can be moved
across the leaf's output write without changing memory. -/
theorem writes_commute (m : Memory) (p : BitVec 64) (v : BitVec 64)
    (writes : List (BitVec 64 × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i : Fin 8, w.1 ≠ p + BitVec.ofNat 64 i.val) :
    (applyWrites m writes).write64 p v = applyWrites (m.write64 p v) writes := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have first : ∀ i : Fin 8, w.1 ≠ p + BitVec.ofNat 64 i.val := apart w (by simp)
    have rest : ∀ z ∈ tail, ∀ i : Fin 8, z.1 ≠ p + BitVec.ofNat 64 i.val :=
      fun z member => apart z (by simp [member])
    change (applyWrites (m.write8 w.1 w.2) tail).write64 p v =
      applyWrites ((m.write64 p v).write8 w.1 w.2) tail
    rw [ih _ rest, write64_commute_patch m p w.1 v w.2 first]

/-- Any finite schedule of stores outside the input preserves its value. -/
theorem read64_writes_disjoint (m : Memory) (p : BitVec 64)
    (writes : List (BitVec 64 × BitVec 8))
    (apart : ∀ w ∈ writes, ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1) :
    (applyWrites m writes).read64 p = m.read64 p := by
  induction writes generalizing m with
  | nil => rfl
  | cons w tail ih =>
    have first : ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ w.1 := apart w (by simp)
    have rest : ∀ z ∈ tail, ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ z.1 :=
      fun z member => apart z (by simp [member])
    change (applyWrites (m.write8 w.1 w.2) tail).read64 p = m.read64 p
    rw [ih _ rest, read64_patch m p w.1 w.2 first]

end Libp2p.VarintLength.ARM64
