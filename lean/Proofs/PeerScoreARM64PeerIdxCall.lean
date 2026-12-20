import Proofs.PeerScoreARM64Preserved
import Proofs.PeerScoreARM64PeerIdxBoundary
import Proofs.PeerIdxARM64Equal
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def indexEvents (c : Call) : List Event :=
  (PeerIdx.ARM64.path.map (PeerIdx.ARM64.eventAt c.peerIndex (c.frame+112) (c.a.state+1328) (c.frame+120))).map Event.index

theorem invokePeerIdx (e : Boundary c s) (lib : Linked c s)
    (h : At c s t c.peerIndex)
    (state : t.readReg64 .x0 = c.a.state) (arg1 : t.readReg64 .x1 = c.frame+112)
    (arg2 : t.readReg64 .x2 = c.frame+120) (link : t.readReg64 .lr = c.base+84)
    (input : t.mem.read64 (c.frame+112) = word (PeerAt.slotOffset c.a.peers c.a.index)) :
    ∃ u, Path c t (indexEvents c) u ∧ At c s u (c.base+84) ∧ Preserved t u ∧
      u.mem.read64 (c.frame+120) = word c.a.index := by
  obtain ⟨entry,eq⟩ := indexBoundary e lib h state arg1 arg2 link input
  obtain ⟨u,_,run,_,pc,_,_,_,memory,env,regs⟩ := PeerIdx.ARM64.executes _ _ entry
  have changeMem := memory.trans eq
  have keep : Preserved t u := by
    refine ⟨env,fun i hi => regs i ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    bv_omega
  obtain ⟨back,result⟩ := keep.resume e h (pc.trans link) 120 (by decide) (by decide) (by decide) _ changeMem
  refine ⟨u,?_,back,keep,result⟩
  have path := Path.index (c:=c) entry run
  have output : t.readReg64 PeerIdx.ARM64.x2 = c.frame+120 := arg2
  rw [PeerIdx.ARM64.callTrace,arg1,output,PeerIdx.ARM64.tableField,state] at path
  exact path

end Libp2p.PeerScore.ARM64
