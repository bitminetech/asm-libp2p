import Proofs.PeerScoreARM64PreparePair
import Proofs.PeerScoreARM64PairTopic
import Proofs.PeerScoreARM64PairTemp
import Proofs.PeerScoreARM64JumpPair
import Proofs.PeerScoreARM64ReadPair
import Proofs.PeerScoreARM64PeerTopicAtCall
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


def getCellEvents (c : Call) (i : Nat) :=
  ((preparePairEvents c i ++ pairTopicEvents c i ++ pairTempEvents c i ++ jumpPairEvents c i).map Event.localStep
    ++ pairEvents c) ++ (readPairEvents c i).map Event.localStep

theorem getCell (e : Boundary c s) (lib : Linked c s) (h : At c s t (c.base+140))
    {i : Nat} (hi : i < c.a.q.topicCount) (cur : Cursor c t i) (total : t.readVReg64 16 = x)
    (value : t.readReg64 .x0 = word (Params.paramsOffset c.a.table i)) :
    ∃ u, Path c t (getCellEvents c i) u ∧ At c s u (c.base+204) ∧
      Active c u i ∧ u.readVReg64 16 = x := by
  obtain ⟨_,r1,h1,m1,c1,x1,p1,i1⟩ := preparePair e h hi cur total value
  obtain ⟨_,r2,h2,m2,c2,x2,p2⟩ := pairTopic e h1 hi c1 x1 p1 i1
  obtain ⟨_,r3,h3,m3,c3,x3,p3⟩ := pairTemp e h2 hi c2 x2 p2
  obtain ⟨a,r4,h4,m4,c4,x4,p4,state,input,out,link⟩ := jumpPair e h3 hi c3 x3 p3
  have untouched (m : Memory) (v : Word) (a b : Nat) (al : a % 8 = 0) (bl : b % 8 = 0)
      (lt : a < b) (hi : b < 160) :
      (m.write64 (c.frame+word b) v).read64 (c.frame+word a) = m.read64 (c.frame+word a) :=
    savedWord e _ _ _ _ (c.localAt b hi bl) (c.localAt a (by omega) al) (c.apartAt lt hi)
  have index : a.mem.read64 (c.frame+128) = word c.a.index := by
    rw [m4,m3,m2,m1]
    exact (untouched _ _ 128 152 (by decide) (by decide) (by decide) (by decide)).trans
      ((untouched _ _ 128 136 (by decide) (by decide) (by decide) (by decide)).trans (RandomBlock.store_load _ _ _))
  have topic : a.mem.read64 (c.frame+136) = word i := by
    rw [m4,m3,m2]
    exact (untouched _ _ 136 152 (by decide) (by decide) (by decide) (by decide)).trans
      (RandomBlock.store_load _ _ _)
  obtain ⟨_,r5,h5,regs,res⟩ := invokePeerTopicAt e lib h4 hi state input out link index topic
  obtain ⟨u,r6,h6,_,c6,x6,p6,q6⟩ := readPair e h5 hi (regs.cursor c4) ((regs.fp 16).trans x4)
    ((regs.high 24 (by decide)).trans p4) res
  exact ⟨u,((Path.localSteps (((r1.append r2).append r3).append r4)).append r5).append (.localSteps r6),
    h6,⟨c6,p6,q6⟩,x6⟩

end Libp2p.PeerScore.ARM64
