import Proofs.PeerScoreARM64SaveTotal
import Proofs.PeerScoreARM64JumpIp
import Proofs.PeerScoreARM64RestoreTotal
import Proofs.PeerScoreARM64IpCountCall
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def colocationEvents (c : Call) :=
  ((saveTotalEvents c ++ jumpIpEvents c).map Event.localStep ++ ipEvents c) ++
    (restoreTotalEvents c).map Event.localStep

theorem colocationCount (e : Boundary c s) (lib : Linked c s) (h : At c s t (c.base+420))
    (cur : Context c t) (total : t.readVReg64 16 = x) :
    ∃ u, Path c t (colocationEvents c) u ∧ At c s u (c.base+448) ∧
      Context c u ∧ u.readVReg64 16 = x ∧ u.readReg64 .x0 = count c.a.q := by
  obtain ⟨_,r1,h1,m1,c1,_⟩ := saveTotal e h cur total
  obtain ⟨_,r2,h2,m2,c2,state,query,out,link⟩ := jumpIp e h1 c1
  obtain ⟨_,r3,h3,regs,res,save⟩ := invokeIpCount e lib h2 state query out link
  rw [m2,m1,RandomBlock.store_load] at save
  obtain ⟨u,r4,h4,_,c4,x4,p⟩ := restoreTotal e h3 (regs.ctx c2) res save
  exact ⟨u,((Path.localSteps (r1.append r2)).append r3).append (.localSteps r4),h4,c4,x4,p⟩

end Libp2p.PeerScore.ARM64
