import Proofs.PeerScoreX86_64Global
import Proofs.PeerScoreX86_64SaveTotal
import Proofs.PeerScoreX86_64JumpIp
import Proofs.PeerScoreX86_64IpCountCall
namespace Libp2p.PeerScore.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
variable {rights : Rights} {c : Call} {s t u : Cpu} {m n : Mem} {x y v : Word}
set_option maxRecDepth 24000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

open X86.SoftFloat
variable {a b d : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 28000000

def colocationEvents (c : Call) :=
  ((saveTotalEvents c ++ jumpIpEvents c).map Event.localStep ++ ipEvents c) ++
    (excessEvents c).map Event.localStep

theorem place (e : Boundary rights c s) (lib : Linked rights c s) (h : At c s t (c.base+608))
    (cur : Context c t) (total : low t .x0 = x) :
    ∃ u, Path rights c t (colocationEvents c) u ∧ At c s u (c.base+683) ∧
      Context c u ∧ low u .x0 = colocation .x86_64 c.a.q x := by
  obtain ⟨u1,r1,h1,m1,c1⟩ := saveTotal e h cur total
  obtain ⟨u2,r2,h2,m2,c2,state,arg1,arg2⟩ := jumpIp e h1 c1
  have link : peek u2.mem u2.regs.rsp = c.base+631 := by
    rw [h2.stack,m2,localRead]
  obtain ⟨u3,r3,h3,p,m3,val⟩ := invokeIpCount e lib h2 state arg1 arg2 link
  have saved : peek u3.mem (c.frame+32) = x := by
    erw [m3,
      slotOther e (a:=40) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      linkOther e _ _ (c.localAt 32 (by decide) (by decide)),
      m1,
      localRead]
  obtain ⟨u4,r4,h4,_,c4,out⟩ := applyExcess e h3 (p.context c2) saved val
  exact ⟨u4,((Path.localSteps (r1.append r2)).append r3).append (.localSteps r4),h4,c4,out⟩

end Libp2p.PeerScore.X86_64
