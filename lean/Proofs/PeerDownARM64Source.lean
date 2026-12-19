import Proofs.PeerDownSource
import Proofs.PeerDownARM64Decision
namespace Libp2p.PeerDown.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
open PeerEvict.ARM64 (Stable)
open MeshRemove.ARM64 (thenWrite widen unchanged)
variable {c : Call} {s t u : State} {m n : Memory} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000


theorem sourceWords (e : Boundary c s) (d : Stable (staged c) s.mem t.mem) :
    Original c.a (peek t.mem) := by
  apply original e.geometry e.inputs
  intro x hx keep
  apply MeshRemove.ARM64.kept (x:=x) d
  rintro b ⟨j,hj⟩ hb
  have fixed := keep b ⟨j.val,j.isLt,hj⟩
  rcases fixed with ⟨inside,away⟩|input
  · rcases hb with (stack|edit)|action
    · exact (e.stackApart _ stack).1 inside
    · exact away edit
    · exact e.geometry.separate b inside action
  · have outside := e.geometry.privateRequest _ input
    rcases hb with (stack|edit)|action
    · exact (e.stackApart _ stack).2.1 input
    · exact outside.1 (childWithin e.geometry edit)
    · exact outside.2 action

end Libp2p.PeerDown.ARM64
