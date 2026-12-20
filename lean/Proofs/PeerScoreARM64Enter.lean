import Proofs.PeerScoreARM64Push0
import Proofs.PeerScoreARM64Push2
import Proofs.PeerScoreARM64Push3
import Proofs.PeerScoreARM64Push4
import Proofs.PeerScoreARM64Push5
import Proofs.PeerScoreARM64Push6
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def leadEvents (c : Call) := save0Events c ++ save2Events c ++ save3Events c ++
  save4Events c ++ save5Events c ++ save6Events c

theorem enter (e : Boundary c s) :
    ∃ t, Segment c.base s (leadEvents c) t ∧ At c s t (c.base+28) ∧
      t.readReg64 .x0 = c.a.state ∧ t.readReg64 .x1 = c.a.peer ∧
      t.readReg64 .x2 = c.a.now ∧ t.readReg64 .x3 = c.a.output := by
  obtain ⟨_,r0,h2⟩ := push0 e
  obtain ⟨_,r2,h3⟩ := push2 e h2
  obtain ⟨_,r3,h4⟩ := push3 e h3
  obtain ⟨_,r4,h5⟩ := push4 e h4
  obtain ⟨_,r5,h6⟩ := push5 e h5
  obtain ⟨_,r6,h7⟩ := push6 e h6
  exact ⟨_,((((r0.append r2).append r3).append r4).append r5).append r6,
    ⟨⟨h7.live,h7.frame,h7.keep,h7.saved⟩,h7.pc,h7.sp⟩,
    (h7.old 0 (by decide)).trans e.state,(h7.old 1 (by decide)).trans e.peer,
    (h7.old 2 (by decide)).trans e.now,(h7.old 3 (by decide)).trans e.output⟩

end Libp2p.PeerScore.ARM64
