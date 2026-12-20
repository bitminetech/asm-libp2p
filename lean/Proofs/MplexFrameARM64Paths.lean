import Proofs.MplexFrameARM64Setup
import Requirements.MplexFrameARM64Execution
import Proofs.MplexFrameARM64Dispatch

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def Runs (c : Call) (s : State) (ks : List Stage) (u : State) :=
  ∃ xs, Path c s ks xs u

variable {ks ls : List Stage} {xs : Report}

theorem Runs.join (a : Runs c s ks t) (b : Runs c t ls u) :
    Runs c s (ks ++ ls) u := by
  obtain ⟨xs,h⟩ := a
  induction h with
  | done => exact b
  | next p _ ih =>
    obtain ⟨ys,h⟩ := ih b
    exact ⟨_,.next p h⟩

theorem Runs.code {ev : List Observation} (h : Segment c.base s ev u) :
    Runs c s [.code ev] u := ⟨_,.next ⟨rfl,h⟩ (.done _)⟩

theorem savedField (e : Boundary c s) (m : Arm64.Memory) (v : Word) (j k : Nat)
    (fit : j = 1464 ∨ j = 1472 ∨ j = 1480)
    (loc : c.localWord (c.frame+word k)) :
    (m.write64 (c.a.connection+word j) v).read64 (c.frame+word k) = m.read64 (c.frame+word k) :=
  (keepStore _ _ (fun y hx hy => e.stackApart y (e.slot _ loc y hy)
    (Args.writesData (Args.edit e.geometry (.field fit) hx)))).whole


end Libp2p.MplexFrame.ARM64
