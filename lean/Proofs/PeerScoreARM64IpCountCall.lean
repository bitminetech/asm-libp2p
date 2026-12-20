import Proofs.PeerScoreARM64Preserved
import Proofs.PeerScoreARM64IpCountBoundary
import Proofs.IpCountARM64Equal
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def ipEvents (c : Call) : List Event :=
  (IpCount.ARM64.publicObservations c.count c.a.state (c.a.peer+96) (c.frame+104)
    c.a.q.address c.a.peers c.a.q.entries).map Event.ip

theorem invokeIpCount (e : Boundary c s) (lib : Linked c s) (h : At c s t c.count)
    (state : t.readReg64 .x0 = c.a.state) (query : t.readReg64 .x1 = c.a.peer+96)
    (out : t.readReg64 .x2 = c.frame+104) (link : t.readReg64 .lr = c.base+440) :
    ∃ u, Path c t (ipEvents c) u ∧ At c s u (c.base+440) ∧ Preserved t u ∧
      u.mem.read64 (c.frame+104) = count c.a.q ∧
      u.mem.read64 (c.frame+96) = t.mem.read64 (c.frame+96) := by
  obtain ⟨entry,key⟩ := ipBoundary e lib h state query out link
  obtain ⟨_,pc,_,memory,env,regs⟩ := IpCount.ARM64.call_execution entry
  let u := IpCount.ARM64.roll t (IpCount.ARM64.callSites t c.a.q.entries)
  have run : IpCount.ARM64.Run c.count t u c.a.peers c.a.q.entries := by
    have exec := IpCount.ARM64.observed_call entry
    rw [IpCount.ARM64.public_observations entry] at exec
    exact exec
  rw [out,key] at memory
  have changeMem : u.mem = t.mem.write64 (c.frame+104) (count c.a.q) := memory
  have keep : Preserved t u := by
    refine ⟨env,fun i hi => regs i ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    bv_omega
  obtain ⟨back,result⟩ := keep.resume e h (pc.trans link) 104 (by decide) (by decide) (by decide) _ changeMem
  have savedTotal : u.mem.read64 (c.frame+96) = t.mem.read64 (c.frame+96) := by
    rw [changeMem]
    exact savedWord e _ _ _ _ (c.localAt 104 (by decide) (by decide)) (c.localAt 96 (by decide) (by decide))
      (c.apartAt (j:=96) (k:=104) (by decide) (by decide))
  refine ⟨u,?_,back,keep,result,savedTotal⟩
  have path := Path.ip (c:=c) entry run
  rw [IpCount.ARM64.events,state,query,out,key] at path
  exact path

end Libp2p.PeerScore.ARM64
