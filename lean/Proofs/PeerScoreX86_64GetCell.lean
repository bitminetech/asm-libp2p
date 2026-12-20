import Proofs.PeerScoreX86_64Start
import Proofs.PeerScoreX86_64SaveParam
import Proofs.PeerScoreX86_64PreparePair
import Proofs.PeerScoreX86_64PairTopic
import Proofs.PeerScoreX86_64PairTemp
import Proofs.PeerScoreX86_64JumpPair
import Proofs.PeerScoreX86_64PeerTopicAtCall
import Proofs.PeerScoreX86_64ReadPair
import Proofs.PeerScoreX86_64LoadCells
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

def getCellEvents (c : Call) (i : Nat) :=
  (((((saveParamEvents c i ++ preparePairEvents c i) ++ pairTopicEvents c i) ++
    pairTempEvents c i) ++ jumpPairEvents c i).map Event.localStep ++ pairEvents c) ++
    (readPairEvents c i ++ loadCellsEvents c i).map Event.localStep

theorem getCell (e : Boundary rights c s) (lib : Linked rights c s) (h : At c s t (c.base+175))
    {i : Nat} (hi : i < c.a.q.topicCount) (cur : Cursor c t i) (st : StableInputs c t.mem x)
    (offset : t.regs.rax = word (Params.paramsOffset c.a.table i)) :
    ∃ u, Path rights c t (getCellEvents c i) u ∧ At c s u (c.base+260) ∧
      Active c u i ∧ StableInputs c u.mem x := by
  obtain ⟨u1,r1,h1,m1,c1⟩ := saveParam e h hi cur offset
  obtain ⟨u2,r2,h2,m2,c2,ti⟩ := preparePair e h1 hi c1
  obtain ⟨u3,r3,h3,m3,c3⟩ := pairTopic e h2 hi c2 ti
  obtain ⟨u4,r4,h4,m4,c4⟩ := pairTemp e h3 hi c3
  obtain ⟨u5,r5,h5,m5,c5,state,arg1,arg2⟩ := jumpPair e h4 hi c4
  have link : peek u5.mem u5.regs.rsp = c.base+222 := by
    rw [h5.stack,m5,localRead]
  have input : peek u5.mem (c.frame+64) = word c.a.index := by
    erw [m5,
      linkOther e _ _ (c.localAt 64 (by decide) (by decide)),
      m4,
      slotOther e (a:=88) (b:=64) (by decide) (by decide) (by decide) (by decide) (by decide),
      m3,
      slotOther e (a:=72) (b:=64) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      localRead]
  have topic : peek u5.mem (c.frame+72) = word i := by
    erw [m5,
      linkOther e _ _ (c.localAt 72 (by decide) (by decide)),
      m4,
      slotOther e (a:=88) (b:=72) (by decide) (by decide) (by decide) (by decide) (by decide),
      m3,
      localRead]
  obtain ⟨u6,r6,h6,p,m6,val⟩ := invokePeerTopicAt e lib h5 hi state arg1 arg2 link input topic
  obtain ⟨u7,r7,h7,m7,c7⟩ := readPair e h6 hi (p.cursor c5) val
  have par : peek u7.mem (c.frame+8) = c.a.params i := by
    erw [m7,
      slotOther e (a:=16) (b:=8) (by decide) (by decide) (by decide) (by decide) (by decide),
      m6,
      slotOther e (a:=80) (b:=8) (by decide) (by decide) (by decide) (by decide) (by decide),
      m5,
      linkOther e _ _ (c.localAt 8 (by decide) (by decide)),
      m4,
      slotOther e (a:=88) (b:=8) (by decide) (by decide) (by decide) (by decide) (by decide),
      m3,
      slotOther e (a:=72) (b:=8) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      slotOther e (a:=64) (b:=8) (by decide) (by decide) (by decide) (by decide) (by decide),
      m1,
      localRead]
  have cell : peek u7.mem (c.frame+16) = c.a.cell i := by rw [m7,localRead]
  obtain ⟨u8,r8,h8,m8,c8,params,loc⟩ := loadCells e h7 hi c7 par cell
  have n : peek u8.mem (c.frame+0) = c.a.q.now := by
    erw [m8,
      m7,
      slotOther e (a:=16) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m6,
      slotOther e (a:=80) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m5,
      linkOther e _ _ (c.localAt 0 (by decide) (by decide)),
      m4,
      slotOther e (a:=88) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m3,
      slotOther e (a:=72) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      slotOther e (a:=64) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m1,
      slotOther e (a:=8) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact st.1
  have v : peek u8.mem (c.frame+32) = x := by
    erw [m8,
      m7,
      slotOther e (a:=16) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m6,
      slotOther e (a:=80) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m5,
      linkOther e _ _ (c.localAt 32 (by decide) (by decide)),
      m4,
      slotOther e (a:=88) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m3,
      slotOther e (a:=72) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      slotOther e (a:=64) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m1,
      slotOther e (a:=8) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact st.2
  exact ⟨u8,((Path.localSteps ((((r1.append r2).append r3).append r4).append r5)).append r6).append
    (.localSteps (r7.append r8)),h8,⟨c8,params,loc⟩,n,v⟩

end Libp2p.PeerScore.X86_64
