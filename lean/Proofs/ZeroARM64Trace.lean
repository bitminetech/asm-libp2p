import Models.ZeroARM64Trace
import Proofs.ZeroARM64Frame

namespace Libp2p.Zero.ARM64

open Arm64

theorem Run.observe {base : Address} {sites : List Site} {s t : State}
    (run : Run base sites s t) : ∃ trace, Observed base sites trace s t := by
  induction run with
  | done => exact ⟨[], .done _⟩
  | step one _ ih =>
    obtain ⟨trace, rest⟩ := ih
    exact ⟨_ :: trace, .step one rest⟩

theorem Observed.fetches {base : Address} {sites : List Site} {s t : State}
    {trace : List Event} (observed : Observed base sites trace s t) :
    trace.map Prod.fst = sites.map (pcAt base) := by
  induction observed with
  | done => rfl
  | step one _ same =>
    cases one with
    | exec atPC _ _ => simp only [List.map_cons, atPC, same]

theorem Observed.deterministic {base : Address} {sites : List Site} {s t u : State}
    {trace other : List Event} (first : Observed base sites trace s t)
    (second : Observed base sites other s u) : trace = other ∧ t = u := by
  induction first generalizing other u with
  | done =>
    cases second
    exact ⟨rfl, rfl⟩
  | step one _ ih =>
    cases second with
    | step competing rest =>
      cases one
      cases competing
      obtain ⟨same, endState⟩ := ih rest
      exact ⟨congrArg _ same, endState⟩

end Libp2p.Zero.ARM64
