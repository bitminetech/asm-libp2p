import Proofs.ShellAddressARM64Locality

namespace Libp2p.ShellAddress.ARM64

open Arm64
open ShellSockaddr (Layout)
open ShellSockaddr.ARM64 (Addr Access EventSeparate)
open Libp2p.VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append)
open Libp2p.ShellRoom (InBytes)

private theorem retires_patch {layout : Layout} {base : Addr} {s t : State} {trace : List Access}
    (run : Retires layout (program layout base) trace s t) (a : Addr) (b : BitVec 8)
    (safe : ∀ event ∈ trace, EventSeparate event a) :
    Retires layout (program layout base) trace (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | next one _ ih =>
    exact .next (observed_patch one a b (safe _ (by simp)))
      (ih (fun event member => safe event (by simp [member])))

private theorem retires_patches {layout : Layout} {base : Addr} {s t : State} {events : List Access}
    (run : Retires layout (program layout base) events s t) (writes : List (Addr × BitVec 8))
    (safe : ∀ w ∈ writes, ∀ event ∈ events, EventSeparate event w.1) :
    Retires layout (program layout base) events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w tail ih =>
    change Retires layout (program layout base) events (applyStateWrites (patchState s w.1 w.2) tail)
      (applyStateWrites (patchState t w.1 w.2) tail)
    apply ih (retires_patch run w.1 w.2 (safe w (by simp)))
    intro z member
    exact safe z (by simp [member])

private theorem peers_before {layout : Layout} {base : Addr} {s t : State} {events : List Access}
    (writes : List (Addr × BitVec 8))
    (safe : ∀ w ∈ writes, ∀ event ∈ events, EventSeparate event w.1)
    (run : Interleaves layout (program layout base) events (applyStateWrites s writes) t) :
    Interleaves layout (program layout base) events s t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w tail ih =>
    apply Interleaves.peer w.1 w.2 (safe w (by simp))
    apply ih
    · intro z member; exact safe z (by simp [member])
    · exact run

theorem retires_schedule {layout : Layout} {base : Addr} {s t : State} {events : List Access}
    (run : Retires layout (program layout base) events s t)
    (slots : List (List (Addr × BitVec 8))) (size : slots.length = events.length + 1)
    (safe : ∀ w ∈ slots.flatten, ∀ event ∈ events, EventSeparate event w.1) :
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
        · intro _ _ _ impossible; cases impossible
        · exact .done _
  | cons event rest ih =>
    cases run with
    | next one tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = rest.length + 1 := by simpa using size
        have firstSafe : ∀ w ∈ first, ∀ e ∈ event :: rest, EventSeparate e w.1 := by
          intro w member; apply safe w; simp [member]
        have laterSafe : ∀ w ∈ later.flatten, ∀ e ∈ rest, EventSeparate e w.1 := by
          intro w member e eMember; apply safe w <;> simp [member, eMember]
        have replay := retires_patches (Retires.next one tail) first firstSafe
        cases replay with
        | next firstStep restSteps =>
          have scheduled := ih restSteps later laterSize laterSafe
          have all := Interleaves.cpu firstStep scheduled
          have combined := peers_before first firstSafe all
          simpa [List.flatten_cons, applyStateWrites_append] using combined

end Libp2p.ShellAddress.ARM64
