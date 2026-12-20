import Proofs.PeerScoreARM64PrepareIndex
import Proofs.PeerScoreARM64JumpIndex
import Proofs.PeerScoreARM64ReadIndex
import Proofs.PeerScoreARM64PeerIdxCall
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def startEvents (c : Call) :=
  ((prepareIndexEvents c ++ jumpIndexEvents c).map Event.localStep ++ indexEvents c) ++
    (readIndexEvents c).map Event.localStep

theorem start (e : Boundary c s) (lib : Linked c s) (h : At c s t (c.base+60))
    (cur : Context c t) (peer : t.readReg64 .x0 = c.a.peer) (zero : t.readVReg64 16 = 0) :
    ∃ u, Path c t (startEvents c) u ∧ At c s u (c.base+100) ∧
      Cursor c u 0 ∧ u.readVReg64 16 = 0 := by
  obtain ⟨_,r1,h1,m1,c1,x1⟩ := prepareIndex e h cur peer zero
  obtain ⟨a,r2,h2,m2,c2,x2,state,input,out,link⟩ := jumpIndex e h1 c1 x1
  have slot : a.mem.read64 (c.frame+112) = word (PeerAt.slotOffset c.a.peers c.a.index) := by
    rw [m2,m1,RandomBlock.store_load,Args.peer,BitVec.add_comm c.a.state,BitVec.add_sub_cancel]
  obtain ⟨_,r3,h3,regs,idx⟩ := invokePeerIdx e lib h2 state input out link slot
  obtain ⟨u,r4,h4,_,c4,x4,p,i,n⟩ := readIndex e h3 (regs.ctx c2) ((regs.fp 16).trans x2) idx
  exact ⟨u,((Path.localSteps (r1.append r2)).append r3).append (.localSteps r4),h4,⟨c4,p,i,n⟩,x4⟩

end Libp2p.PeerScore.ARM64
