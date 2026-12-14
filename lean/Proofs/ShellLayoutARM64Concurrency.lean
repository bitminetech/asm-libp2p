import Proofs.ShellLayoutARM64Steps
import Requirements.ShellLayoutARM64
import Proofs.VarintLengthARM64Concurrency

namespace Libp2p.ShellLayout.ARM64
open Arm64
open Libp2p.VarintLength.ARM64 (Access observe accessGranted patchState applyStateWrites
  applyStateWrites_append canRead_patch read64_patch write8_allPerm write64_commute_patch)

private theorem load_grant_patch (s : State) (a : BitVec 64) (b : BitVec 8)
    (offset : BitVec 64) (readable : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true)
    (separate : ∀ i : Fin 8, s.readReg64 .x0 + offset + BitVec.ofNat 64 i.val ≠ a) :
    (patchState s a b).mem.canRead ((patchState s a b).readReg64 .x0 + offset) 8 = true := by
  change (s.mem.write8 a b).canRead (s.readReg64 .x0 + offset) 8 = true
  rw [canRead_patch _ _ _ _ separate]
  exact readable

private theorem load_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (offset : BitVec 64) (dst : Reg)
    (readable : s.mem.canRead (s.readReg64 .x0 + offset) 8 = true)
    (separate : ∀ i : Fin 8, s.readReg64 .x0 + offset + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst (.ldr .W64 .X64 false dst (.Offset .x0 offset)) (patchState s a b) =
      patchState ((program base).evalInst (.ldr .W64 .X64 false dst (.Offset .x0 offset)) s) a b := by
  rw [load _ _ _ _ (load_grant_patch _ _ _ _ readable separate), load _ _ _ _ readable]
  have same := read64_patch s.mem (s.readReg64 .x0 + offset) a b separate
  change ((s.setMem (s.mem.write8 a b)).writeReg64 dst
    ((s.mem.write8 a b).read64 (s.readReg64 .x0 + offset))).advancePC = _
  rw [same]
  cases dst <;> rfl

private theorem store_grant_patch (s : State) (a : BitVec 64) (b : BitVec 8)
    (d : BitVec 64) (writable : s.mem.canWrite (s.readReg64 .x1 + d) 8 = true) :
    (patchState s a b).mem.canWrite ((patchState s a b).readReg64 .x1 + d) 8 = true := by
  change (s.mem.write8 a b).canWrite (s.readReg64 .x1 + d) 8 = true
  simpa [Memory.canWrite, write8_allPerm] using writable

private theorem store_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (d : BitVec 64) (r : Reg) (writable : s.mem.canWrite (s.readReg64 .x1 + d) 8 = true)
    (separate : ∀ i : Fin 8, s.readReg64 .x1 + d + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst (.str .X64 r (.Offset .x1 d)) (patchState s a b) =
      patchState ((program base).evalInst (.str .X64 r (.Offset .x1 d)) s) a b := by
  have updated := store_grant_patch s a b d writable
  rw [store base (patchState s a b) r .x1 d (by decide) (by simpa using updated),
    store base s r .x1 d (by decide) (by simpa using writable)]
  have commutes := write64_commute_patch s.mem (s.readReg64 .x1 + d) a
    (s.readReg64 r) b (fun i equality => separate i (by simpa using equality.symm))
  change (s.setMem ((s.mem.write8 a b).write64 (s.readReg64 .x1 + d) (s.readReg64 r))).advancePC = _
  rw [commutes]
  rfl

set_option maxHeartbeats 3000000 in
private theorem instruction_patch (base : BitVec 64) (s : State) (a : BitVec 64) (b : BitVec 8)
    (inst : Instr) (leaf : inst ∈ instructions) (grant : accessGranted s inst)
    (apart : ∀ p, (observe s inst).2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    (program base).evalInst inst (patchState s a b) =
      patchState ((program base).evalInst inst s) a b ∧
    accessGranted (patchState s a b) inst ∧ observe (patchState s a b) inst = observe s inst := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at leaf
  rcases leaf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try exact ⟨rfl, trivial, rfl⟩
  · have separate := apart _ rfl
    exact ⟨load_patch base s a b 0 .x2 grant separate, load_grant_patch s a b 0 grant separate, rfl⟩
  · have separate := apart _ rfl
    exact ⟨load_patch base s a b 8 .x3 grant separate, load_grant_patch s a b 8 grant separate, rfl⟩
  · refine ⟨?_, trivial, rfl⟩
    change (if s.readReg64 .x2 == 0 then (patchState s a b).setPC (s.pc + 104)
      else (patchState s a b).advancePC) =
        patchState (if s.readReg64 .x2 == 0 then s.setPC (s.pc + 104) else s.advancePC) a b
    split <;> rfl
  · refine ⟨?_, trivial, rfl⟩
    change (if s.pstate.c && !s.pstate.z then (patchState s a b).setPC (s.pc + 92)
      else (patchState s a b).advancePC) =
        patchState (if s.pstate.c && !s.pstate.z then s.setPC (s.pc + 92) else s.advancePC) a b
    split <;> rfl
  · refine ⟨?_, trivial, rfl⟩
    change (if !s.pstate.c then (patchState s a b).setPC (s.pc + 80)
      else (patchState s a b).advancePC) =
        patchState (if !s.pstate.c then s.setPC (s.pc + 80) else s.advancePC) a b
    split <;> rfl
  · refine ⟨?_, trivial, rfl⟩
    change (if s.pstate.c && !s.pstate.z then (patchState s a b).setPC (s.pc + 68)
      else (patchState s a b).advancePC) =
        patchState (if s.pstate.c && !s.pstate.z then s.setPC (s.pc + 68) else s.advancePC) a b
    split <;> rfl
  · exact ⟨store_patch base s a b 0 .x7 grant (apart _ rfl), store_grant_patch s a b 0 grant, rfl⟩
  · exact ⟨store_patch base s a b 8 .x2 grant (apart _ rfl), store_grant_patch s a b 8 grant, rfl⟩
  · exact ⟨store_patch base s a b 16 .x3 grant (apart _ rfl), store_grant_patch s a b 16 grant, rfl⟩
  · exact ⟨store_patch base s a b 24 .x4 grant (apart _ rfl), store_grant_patch s a b 24 grant, rfl⟩
  · exact ⟨store_patch base s a b 32 .x5 grant (apart _ rfl), store_grant_patch s a b 32 grant, rfl⟩
  · exact ⟨store_patch base s a b 40 .x6 grant (apart _ rfl), store_grant_patch s a b 40 grant, rfl⟩

theorem observed_patch {base : BitVec 64} {s t : State} {event : Access}
    (step : ObservedStep (program base) s t event) (a : BitVec 64) (b : BitVec 8)
    (code : ∀ j : Fin 4, event.1 + BitVec.ofNat 64 j.val ≠ a)
    (data : ∀ p, event.2 = some p → ∀ i : Fin 8, p + BitVec.ofNat 64 i.val ≠ a) :
    ObservedStep (program base) (patchState s a b) (patchState t a b) event := by
  cases step with
  | exec running fetched leaf grant =>
    have stable : ∀ j : Fin 4, s.pc + BitVec.ofNat 64 j.val ≠ a := code
    have fetchSame : (program base).fetchMem (patchState s a b).mem (patchState s a b).pc =
        (program base).fetchMem s.mem s.pc := by
      simpa only [Program.fetchMem] using Libp2p.VarintLength.ARM64.fetch_patch base s a b stable
    obtain ⟨commute, allowed, eventSame⟩ := instruction_patch base s a b _ leaf grant data
    rw [← commute, ← eventSame]
    exact .exec running (fetchSame.trans fetched) leaf allowed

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

end Libp2p.ShellLayout.ARM64
