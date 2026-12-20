import Proofs.PeerScoreARM64Preserved
import Proofs.PeerScoreARM64PeerTopicAtBoundary
import Proofs.PeerTopicAtARM64Equal
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false

def pairEvents (c : Call) : List Event :=
  (PeerTopicAt.ARM64.path.map (PeerTopicAt.ARM64.eventAt c.cell (c.frame+128) c.a.state (c.frame+144))).map Event.pair

theorem invokePeerTopicAt (e : Boundary c s) (lib : Linked c s)
    (h : At c s t c.cell) {i : Nat} (hi : i < c.a.q.topicCount)
    (state : t.readReg64 .x0 = c.a.state) (arg1 : t.readReg64 .x1 = c.frame+128)
    (arg2 : t.readReg64 .x2 = c.frame+144) (link : t.readReg64 .lr = c.base+184)
    (input : t.mem.read64 (c.frame+128) = word c.a.index) (topic : t.mem.read64 (c.frame+136) = word i) :
    ∃ u, Path c t (pairEvents c) u ∧ At c s u (c.base+184) ∧ Preserved t u ∧
      u.mem.read64 (c.frame+144) = word (PeerTopicAt.slotOffset c.a.rows c.a.q.topicCount c.a.index i) := by
  obtain ⟨entry,eq⟩ := pairBoundary e lib h hi state arg1 arg2 link input topic
  obtain ⟨u,_,run,_,pc,_,_,_,memory,env,regs⟩ := PeerTopicAt.ARM64.executes _ _ entry
  have changeMem := memory.trans eq
  have keep : Preserved t u := by
    refine ⟨env,fun i hi => regs i ?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    bv_omega
  obtain ⟨back,result⟩ := keep.resume e h (pc.trans link) 144 (by decide) (by decide) (by decide) _ changeMem
  refine ⟨u,?_,back,keep,result⟩
  have path := Path.pair (c:=c) entry run
  have output : t.readReg64 PeerTopicAt.ARM64.x2 = c.frame+144 := arg2
  rw [PeerTopicAt.ARM64.callTrace,arg1,output,state] at path
  exact path

end Libp2p.PeerScore.ARM64
