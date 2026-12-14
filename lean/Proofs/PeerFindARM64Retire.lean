import Proofs.PeerFindARM64Schedule
import Proofs.PeerFindARM64Stable

namespace Libp2p.PeerFind.ARM64
open Arm64
open ByteEquality.ARM64 (Event)
open MplexHeader (Disjoint Span subspan)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open Discv5.Baseline (Region)
set_option maxRecDepth 6000
set_option maxHeartbeats 2200000

variable {base : Address} {s u t : State} {extent table : Nat} {id : PeerID} {es : List Entry}

open VarintLength.ARM64 (StepsN)

theorem ObservedStep.step {e : Event} (one : ObservedStep base e s t) :
    Step (program base) s t := by
  cases one with
  | wrapper i pc live loaded grant => exact .exec live loaded
  | comparison inner =>
    cases inner with
    | @wrapper i _ _ h =>
      obtain ⟨pc,live,fetch,rfl⟩ := h
      rw [silent_eval _ (program base) _ (cmp_silent i)]
      exact .exec live fetch
    | @callee i _ _ h =>
      cases h with
      | exec pc live fetch =>
        rw [silent_eval _ (program base) _ (eq_silent i)]
        exact .exec live fetch

theorem Run.count {events : List Event} (run : Run base events s t) :
    StepsN (program base) events.length s t := by
  have p := run.path
  clear run
  induction p with
  | done => exact .refl _
  | next one _ ih => exact .step one.step ih

theorem step_unique (first : Step (program base) s t) (second : Step (program base) s u) :
    t = u := by
  have noHooks (pc : Address) : (program base).externAt? pc = none := rfl
  cases first <;> cases second <;> simp_all

theorem steps_unique {n : Nat} (first : StepsN (program base) n s t)
    (second : StepsN (program base) n s u) : t = u := by
  induction first generalizing u with
  | refl => cases second; rfl
  | step one rest ih =>
    cases second with
    | step other tail =>
      have same := step_unique one other
      subst same
      exact ih tail

#print axioms Run.count
#print axioms steps_unique
end Libp2p.PeerFind.ARM64
