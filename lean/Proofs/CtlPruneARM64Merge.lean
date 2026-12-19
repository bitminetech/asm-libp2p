import Proofs.CtlPruneARM64Name
import Proofs.CtlPruneARM64BadName
import Proofs.CtlPruneARM64Extension
import Proofs.CtlPruneARM64BadDelay
import Proofs.CtlPruneARM64ShortDelay
import Proofs.CtlPruneARM64LongDelay
import Models.CtlPruneARM64Loop

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {pos : Nat} {f : Fields}

theorem update (e : Boundary c s) (h : Advanced c s t pos f) :
    ∃ u, Segment c.base t (updateEvents c (answer c pos)) u ∧
      Cursor c s u (pos+(answer c pos).next.toNat) (accept f pos (answer c pos)) := by
  unfold updateEvents accept
  simp only [show (7#64) = (7 : Word) from rfl]
  by_cases k1 : (answer c pos).key >>> 3 = 1
  · rw [if_pos k1,if_pos k1]
    by_cases w2 : (answer c pos).key &&& 7 = 2
    · rw [if_pos w2,if_pos w2]; exact namePath e h k1 w2
    · rw [if_neg w2,if_neg w2]; exact badNamePath e h k1 w2
  rw [if_neg k1,if_neg k1]
  by_cases k3 : (answer c pos).key >>> 3 = 3
  · rw [if_pos k3,if_pos k3]
    by_cases w0 : (answer c pos).key &&& 7 = 0
    · rw [if_pos w0,if_pos w0]
      by_cases small : (answer c pos).value < 86400
      · rw [if_pos small]; exact shortDelayPath e h k1 k3 w0 small
      · rw [if_neg small]; exact longDelayPath e h k1 k3 w0 small
    · rw [if_neg w0,if_neg w0]; exact badDelayPath e h k1 k3 w0
  · rw [if_neg k3,if_neg k3]; exact extensionPath e h k1 k3

theorem updateCost (c : Call) (r : PbNext.Response) : (updateEvents c r).length ≤ 22 := by
  unfold updateEvents
  simp only [nameEvents,badNameEvents,extensionEvents,badDelayEvents,shortDelayEvents,longDelayEvents]
  split <;> split <;> try rfl
  all_goals repeat' first | split | simp

theorem parserExact {xs : List PbNext.Label} (run : ScanRun c pos s t xs) :
    PbNext.ARM64.events c.decoder s (next c.a.q pos) xs = parserTrace c pos xs := by
  have eq (j : Nat) : PbNext.ARM64.event c.decoder s (next c.a.q pos) j = parserEvent c pos j := by
    funext k
    simp only [PbNext.ARM64.event,parserEvent,run.io,run.src]
    rfl
  have blocks : PbNext.ARM64.blockTrace c.decoder s (next c.a.q pos) =
      fun l => (PbNext.ARM64.path l.block).map (parserEvent c pos l.pos) := by
    funext l
    rw [PbNext.ARM64.blockTrace,eq]
  rw [PbNext.ARM64.events,parserTrace,blocks,eq]

theorem parserCost {xs : List PbNext.Label} (run : ScanRun c pos s t xs) :
    (parserTrace c pos xs).length ≤ 568 := by
  rw [← parserExact run]
  exact PbNext.ARM64.cost s c.decoder run.schedule

end Libp2p.CtlPrune.ARM64
