import Proofs.PeerDownSource
import Proofs.PeerDownX86_64Decision
namespace Libp2p.PeerDown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable)
open MeshRemove.X86_64 (thenWrite widen unchanged)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y : Word}
set_option maxRecDepth 18000
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000


theorem sourceWords (e : Boundary rights c s) (d : Stable (staged c) s.mem t.mem) :
    Original c.a (peek t.mem) := by
  apply original e.geometry e.inputs
  intro x hx keep
  apply MeshRemove.X86_64.kept (x:=x) d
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

end Libp2p.PeerDown.X86_64
