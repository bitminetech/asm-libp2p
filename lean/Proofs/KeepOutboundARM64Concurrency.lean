import Proofs.KeepOutboundARM64Locality

namespace Libp2p.KeepOutbound.ARM64
open Arm64
open Reference.KeepOutbound
open ListOutbound.ARM64 (Span)
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
open VarintLength.ARM64 (patchState applyStateWrites applyStateWrites_append ambient write8_allPerm)
variable {base : Address} {s t u : State} {tr tr' : List Access} {inst : Instr}
set_option maxHeartbeats 4500000

theorem Retires.patch (run : Retires base tr s t) (a : Address) (b : BitVec 8)
    (safe : ∀ ev ∈ tr, PeerSafe ev a) : Retires base tr (patchState s a b) (patchState t a b) := by
  induction run with
  | done => exact .done _
  | @step s u trace inst live fetched site grant rest ih =>
    have ok := safe _ List.mem_cons_self
    have away : ¬ Span s.pc 4 a := by
      have p := ok.1
      rw [observedPC] at p
      exact p
    have tail := ih (fun ev he => safe ev (List.mem_cons_of_mem _ he))
    rw [← commute base s a b site.scalarInst ok] at tail
    have both := Retires.step (s:=patchState s a b) live
      ((fetch_patch (b:=b) (base:=base) away).trans fetched) site
      (permissions s a b site.scalarInst ok grant) tail
    rw [observe_patch] at both
    exact both

theorem Retires.patches {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (writes : List PeerWrite)
    (safe : ∀ w ∈ writes, ∀ e ∈ events, PeerSafe e w.1) :
    Retires base events (applyStateWrites s writes) (applyStateWrites t writes) := by
  induction writes generalizing s t with
  | nil => exact run
  | cons w rest ih =>
    exact ih (run.patch w.1 w.2 (safe w List.mem_cons_self))
      (fun k mem => safe k (List.mem_cons_of_mem _ mem))

theorem Retires.schedule {base : BitVec 64} {s t : State} {events : List Access}
    (run : Retires base events s t) (slots : List (List PeerWrite))
    (length : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, ∀ e ∈ events, PeerSafe e w.1) :
    Interleaves base s events slots (applyStateWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run
    cases slots with
    | nil => simp at length
    | cons trailing rest =>
      have empty : rest = [] := List.length_eq_zero_iff.mp (by simpa using length)
      subst rest
      simpa using Interleaves.done (base := base) _ trailing
  | cons e tail ih =>
    cases slots with
    | nil => simp at length
    | cons first rest =>
      have batch : ∀ w ∈ first, ∀ e' ∈ e :: tail, PeerSafe e' w.1 :=
        fun w hw e' hs => allowed w (by simp [hw]) e' hs
      have patches := run.patches first batch
      cases patches with
      | step live fetched site grant remaining =>
        rw [List.flatten_cons, applyStateWrites_append]
        exact .cpu (.step live fetched site grant (.done _)) (ih remaining rest (by simpa using length) (fun w hw e' hs =>
          allowed w (by simp [hw]) e' (List.mem_cons_of_mem _ hs)))

end Libp2p.KeepOutbound.ARM64
