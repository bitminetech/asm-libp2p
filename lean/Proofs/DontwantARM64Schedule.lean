import Proofs.DontwantARM64Steps
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.Dontwant.ARM64
open Arm64
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append
  read64_patch write64_commute_patch write8_allPerm patch_setPC)

private theorem read32_patch (m : Memory) (p a : Word) (b : BitVec 8)
    (apart : ∀ j : Fin 4, p + BitVec.ofNat 64 j.val ≠ a) :
    (m.write8 a b).read32 p = m.read32 p := by
  have cell (j : Fin 4) : (m.write8 a b).cells (p + BitVec.ofNat 64 j.val) =
      m.cells (p + BitVec.ofNat 64 j.val) := by simp [Memory.write8, apart j]
  have h0 := cell 0
  have h1 := cell 1
  have h2 := cell 2
  have h3 := cell 3
  change (m.write8 a b).cells (p + 0#64) = m.cells (p + 0#64) at h0
  change (m.write8 a b).cells (p + 1#64) = m.cells (p + 1#64) at h1
  change (m.write8 a b).cells (p + 2#64) = m.cells (p + 2#64) at h2
  change (m.write8 a b).cells (p + 3#64) = m.cells (p + 3#64) at h3
  simp only [Memory.read32, Memory.read8, h0, h1, h2, h3]

theorem fetch_patch (base : Word) (s : State) (a : Word) (b : BitVec 8)
    (apart : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a) :
    (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
      (program base).fetchMem s.mem s.pc := by
  change (program base).fetchMem (s.mem.write8 a b) s.pc = _
  simp only [Program.fetchMem, Memory.canExec, write8_allPerm, read32_patch _ _ _ _ apart]
  rfl

private theorem load_commutes (s : State) (a : Word) (b : BitVec 8) (dst : Reg) (p : Word)
    (apart : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ a) :
    ARM64.load (patchState s a b) dst p = patchState (ARM64.load s dst p) a b := by
  cases dst <;> simp [ARM64.load, ARM64.write, patchState, State.advancePC, State.setPC,
    State.setMem, State.writeReg64, read64_patch _ _ _ _ apart]

private theorem store_commutes (s : State) (a : Word) (b : BitVec 8) (p v : Word)
    (apart : ∀ j : Fin 8, p + BitVec.ofNat 64 j.val ≠ a) :
    ((patchState s a b).setMem ((patchState s a b).mem.write64 p v)).advancePC =
      patchState (s.setMem (s.mem.write64 p v)).advancePC a b := by
  change (s.setMem ((s.mem.write8 a b).write64 p v)).advancePC = _
  rw [write64_commute_patch _ _ _ _ _ (fun j => (apart j).symm)]
  rfl

set_option maxHeartbeats 1200000 in
theorem step_patch (s : State) (i : Fin 39) (a : Word) (b : BitVec 8)
    (apart : Separate (s.pc, accesses s instructions[i.val]) a) :
    stepEffect (patchState s a b) i.val = patchState (stepEffect s i.val) a b := by
  obtain ⟨i, bound⟩ := i
  have index : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 := by omega
  rcases index with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply load_commutes s a b .x12
    exact apart.2 _ _ (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes] <;> rfl))
  · apply load_commutes s a b .x4
    exact apart.2 _ _ (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes] <;> rfl))
  · rfl
  · apply load_commutes s a b .x3
    exact apart.2 _ _ (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes] <;> rfl))
  · rfl
  · rfl
  · rfl
  · apply load_commutes s a b .x5
    exact apart.2 _ _ (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes] <;> rfl))
  · rfl
  · apply load_commutes s a b .x14
    exact apart.2 _ _ (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes] <;> rfl))
  · apply load_commutes s a b .x15
    exact apart.2 _ _ (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes] <;> rfl))
  · change (if s.readReg64 .x12 = 0#64 then _ else _) = _
    split <;> simp [stepEffect, patchState, State.setPC, State.setMem, State.advancePC, *]
  · apply load_commutes s a b .x8
    exact apart.2 _ _ (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes] <;> rfl))
  · rfl
  · change (if !s.pstate.z then _ else _) = _
    split <;> simp [stepEffect, patchState, State.setPC, State.setMem, State.advancePC, *]
  · apply load_commutes s a b .x8
    exact apart.2 _ _ (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes] <;> rfl))
  · rfl
  · rfl
  · change (if s.pstate.c then _ else _) = _
    split <;> simp [stepEffect, patchState, State.setPC, State.setMem, State.advancePC, *]
  · rfl
  · rfl
  · change (if s.pstate.z then _ else _) = _
    split <;> simp [stepEffect, patchState, State.setPC, State.setMem, State.advancePC, *]
  · rfl
  · rfl
  · have diff : (s.readReg64 .x10) ≠ a := by
      simpa using apart.2 (s.readReg64 .x10) 1 (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes])) 0
    have same : (s.mem.write8 a b).read8 (s.readReg64 .x10) = s.mem.read8 (s.readReg64 .x10) := by
      simp [Memory.read8, Memory.write8, diff]
    change write (patchState s a b) .x10 (((s.mem.write8 a b).read8 (s.readReg64 .x10)).setWidth 64) = _
    rw [same]
    rfl
  · have diff : (s.readReg64 .x11 + 16#64) ≠ a := by
      simpa using apart.2 (s.readReg64 .x11 + 16#64) 1 (Or.inl (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes])) 0
    have same : (s.mem.write8 a b).read8 (s.readReg64 .x11 + 16#64) = s.mem.read8 (s.readReg64 .x11 + 16#64) := by
      simp [Memory.read8, Memory.write8, diff]
    change write (patchState s a b) .x11 (((s.mem.write8 a b).read8 (s.readReg64 .x11 + 16#64)).setWidth 64) = _
    rw [same]
    rfl
  · rfl
  · change (if !s.pstate.z then _ else _) = _
    split <;> simp [stepEffect, patchState, State.setPC, State.setMem, State.advancePC, *]
  · rfl
  · exact patch_setPC s a (s.pc + (-36)) b
  · rfl
  · rfl
  · exact patch_setPC s a (s.pc + (-84)) b
  · rfl
  · rfl
  · rfl
  · apply store_commutes s a b (s.readReg64 .x2) (s.readReg64 .x7)
    exact apart.2 _ _ (Or.inr (by simp [instructions, accesses, evalAddrMode, MemWidth.bytes]))
  · rfl
  · rfl

private theorem allNoLazyFree_patch (m : Memory) (p a : Word) (b : BitVec 8) (n : Nat)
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

private theorem read_grant (m : Memory) (p a : Word) (b : BitVec 8) (n : Nat)
    (apart : ∀ j : Fin n, p + BitVec.ofNat 64 j.val ≠ a)
    (grant : m.canRead p n = true) : (m.write8 a b).canRead p n = true := by
  simpa only [Memory.canRead, write8_allPerm, allNoLazyFree_patch _ _ _ _ _ apart] using grant

private theorem address_patch (s : State) (a : Word) (b : BitVec 8) (mode : AddrMode) :
    evalAddrMode (patchState s a b) mode = evalAddrMode s mode := by
  cases mode <;> rfl

private theorem grant_patch (s : State) (a : Word) (b : BitVec 8) (i : Fin 39)
    (grant : permitted s instructions[i.val])
    (apart : Separate (s.pc, accesses s instructions[i.val]) a) :
    permitted (patchState s a b) instructions[i.val] := by
  generalize same : instructions[i.val] = instruction at grant apart ⊢
  cases instruction <;> simp only [permitted] at grant ⊢
  all_goals try exact True.intro
  case ldr _ width _ _ mode =>
    rw [address_patch]
    exact read_grant _ _ _ _ _ (apart.2 _ _ (Or.inl (by simp [accesses]))) grant
  case str width reg mode =>
    rw [address_patch]
    change (s.mem.write8 a b).canWrite (evalAddrMode s mode).1 width.bytes = true
    simpa only [Memory.canWrite, write8_allPerm] using grant
  case ldp width load first second mode =>
    cases width <;> cases load <;> try trivial
    simp only [address_patch]
    exact ⟨read_grant _ _ _ _ _ (apart.2 _ _ (Or.inl (by simp [accesses]))) grant.1,
      read_grant _ _ _ _ _ (apart.2 _ _ (Or.inl (by simp [accesses]))) grant.2⟩

private theorem observe_patch (s : State) (i : Fin 39) (a : Word) (b : BitVec 8) :
    ((patchState s a b).pc, accesses (patchState s a b) instructions[i.val]) =
      (s.pc, accesses s instructions[i.val]) := by
  generalize instructions[i.val] = inst
  cases inst <;> simp only [accesses]
  all_goals rfl

theorem ObservedStep.patch {base : Word} {s t : State} {event : Observation}
    (retired : ObservedStep base s event t) (a : Word) (b : BitVec 8)
    (apart : Separate event a) :
    ObservedStep base (patchState s a b) event (patchState t a b) := by
  cases retired with
  | retire i live fetched grant =>
    have grant' := grant_patch s a b i grant apart
    have same := observe_patch s i a b
    have next := ObservedStep.retire (base := base) i (s := patchState s a b) live
      ((fetch_patch base s a b apart.1).trans fetched) grant'
    rw [same, instruction_effect base i _ grant', step_patch s i a b apart,
      ← instruction_effect base i s grant] at next
    exact next

theorem ObservedRun.patch {base : Word} {s t : State} {events : List Observation}
    (run : ObservedRun base s events t) (a : Word) (b : BitVec 8)
    (apart : ∀ event ∈ events, Separate event a) :
    ObservedRun base (patchState s a b) events (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one tail ih =>
    exact .next (one.patch a b (apart _ (by simp))) (ih (fun event member => apart event (by simp [member])))

theorem ObservedRun.patches {base : Word} {s t : State} {events : List Observation}
    (run : ObservedRun base s events t) (writes : List Write) (apart : Disjoint writes events) :
    ObservedRun base (applyStateWrites s writes) events (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (apart w (by simp))) (fun x member => apart x (by simp [member]))

private theorem writes_keepPermission (s : State) (writes : List Write) (a : Word) :
    (applyStateWrites s writes).mem.canWrite a 1 = s.mem.canWrite a 1 := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih =>
    change (applyStateWrites (patchState s w.1 w.2) rest).mem.canWrite a 1 = _
    rw [ih]
    exact write8_allPerm s.mem w.1 a w.2 (fun p => p.w && !p.x) 1

private theorem observed_keepPermission {base : Word} {s t : State} {event : Observation}
    (step : ObservedStep base s event t) (a : Word) :
    t.mem.canWrite a 1 = s.mem.canWrite a 1 := by
  cases step with
  | retire i live fetched grant =>
    rw [instruction_effect base i s grant]
    obtain ⟨i, bound⟩ := i
    have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 := by omega
    have pc (u : State) (dest : Word) : (u.setPC dest).mem = u.mem := rfl
    have adv (u : State) : u.advancePC.mem = u.mem := rfl
    have flags (u : State) (v : PState) : (u.setPState v).mem = u.mem := rfl
    have memory (u : State) (v : Memory) : (u.setMem v).mem = v := rfl
    have reg (u : State) (index : BitVec 5) (v : Word) : (u.writeReg64 (.gpr index) v).mem = u.mem := by
      by_cases zr : index = 31#5 <;> simp [State.writeReg64, zr]
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp only [stepEffect]
    all_goals
      try split
    all_goals simp only [ARM64.load, ARM64.write, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.x6, Reg.x7, Reg.x8, Reg.x9, Reg.x10,
      pc, adv, flags, memory, reg, Memory.canWrite, Memory.write64, write8_allPerm]

private theorem peers_before {base : Word} {s t : State} {events : List Observation}
    (writes : List Write) (apart : Disjoint writes events)
    (allowed : ∀ w ∈ writes, s.mem.canWrite w.1 1 = true)
    (tail : Interleaves base (applyStateWrites s writes) events t) :
    Interleaves base s events t := by
  induction writes generalizing s with
  | nil => exact tail
  | cons w rest ih =>
    apply Interleaves.peer w.1 w.2 (apart w (by simp)) (allowed w (by simp))
    apply ih (fun x member => apart x (by simp [member])) ?_ tail
    intro x member
    exact (writes_keepPermission s [w] x.1).trans (allowed x (by simp [member]))

/-- Any authorized finite slot list preserves all fetched PCs and accessed data byte ranges. -/
theorem schedule {base : Word} {s t : State} {events : List Observation}
    (run : ObservedRun base s events t) (slots : List (List Write))
    (size : slots.length = events.length + 1) (apart : Disjoint slots.flatten events)
    (allowed : ∀ w ∈ slots.flatten, s.mem.canWrite w.1 1 = true) :
    Interleaves base s events (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state =>
      cases slots with
      | nil => simp at size
      | cons first tail =>
        have empty : tail = [] := by
          cases tail with
          | nil => rfl
          | cons x xs => simp at size
        subst tail
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at apart allowed ⊢
        exact peers_before first apart allowed (.done _)
  | cons event rest ih =>
    cases slots with
    | nil => simp at size
    | cons first later =>
      have laterSize : later.length = rest.length + 1 := by simpa using size
      have firstApart : Disjoint first (event :: rest) := by
        intro w member
        exact apart w (by simp [member])
      have laterApart : Disjoint later.flatten rest := by
        intro w member e eMember
        exact apart w (by simp [member]) e (by simp [eMember])
      have firstAllowed : ∀ w ∈ first, s.mem.canWrite w.1 1 = true := by
        intro w member
        exact allowed w (by simp [member])
      have replay := run.patches first firstApart
      cases replay with
      | next one tail =>
        have scheduled := ih tail later laterSize laterApart (by
          intro w member
          rw [observed_keepPermission one, writes_keepPermission]
          exact allowed w (by simp [member]))
        have combined := peers_before first firstApart firstAllowed (.cpu one scheduled)
        simpa only [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.Dontwant.ARM64
