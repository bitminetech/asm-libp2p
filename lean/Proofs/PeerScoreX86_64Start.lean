import Proofs.PeerScoreX86_64PrepareIndex
import Proofs.PeerScoreX86_64JumpIndex
import Proofs.PeerScoreX86_64PeerIdxCall
import Proofs.PeerScoreX86_64ReadIndex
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

def StableInputs (c : Call) (m : Mem) (x : Word) :=
  peek m (c.frame+0) = c.a.q.now ∧ peek m (c.frame+32) = x

def startEvents (c : Call) :=
  ((prepareIndexEvents c ++ jumpIndexEvents c).map Event.localStep ++ indexEvents c) ++
    (readIndexEvents c).map Event.localStep

theorem start (e : Boundary rights c s) (lib : Linked rights c s) (h : At c s t (c.base+57))
    (cur : Context c t) (peer : t.regs.rdi = c.a.peer) (st : StableInputs c t.mem x) :
    ∃ u, Path rights c t (startEvents c) u ∧ At c s u (c.base+101) ∧
      Cursor c u 0 ∧ StableInputs c u.mem x := by
  obtain ⟨u1,r1,h1,m1,c1⟩ := prepareIndex e h cur peer
  obtain ⟨u2,r2,h2,m2,c2,state,arg1,arg2⟩ := jumpIndex e h1 c1
  have link : peek u2.mem u2.regs.rsp = c.base+83 := by
    rw [h2.stack,m2,localRead]
  have input : peek u2.mem (c.frame+48) = word (PeerAt.slotOffset c.a.peers c.a.index) := by
    erw [m2,
      linkOther e _ _ (c.localAt 48 (by decide) (by decide)),
      m1,
      localRead]; rw [Args.peer,BitVec.add_comm c.a.state,BitVec.add_sub_cancel]
  obtain ⟨u3,r3,h3,p,m3,val⟩ := invokePeerIdx e lib h2 state arg1 arg2 link input
  obtain ⟨u4,r4,h4,m4,c4,ix,ix0,lim⟩ := readIndex e h3 (p.context c2) val
  have n : peek u4.mem (c.frame+0) = c.a.q.now := by
    erw [m4,
      m3,
      slotOther e (a:=56) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      linkOther e _ _ (c.localAt 0 (by decide) (by decide)),
      m1,
      slotOther e (a:=48) (b:=0) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact st.1
  have v : peek u4.mem (c.frame+32) = x := by
    erw [m4,
      m3,
      slotOther e (a:=56) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide),
      m2,
      linkOther e _ _ (c.localAt 32 (by decide) (by decide)),
      m1,
      slotOther e (a:=48) (b:=32) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact st.2
  exact ⟨u4,((Path.localSteps (r1.append r2)).append r3).append (.localSteps r4),h4,
    ⟨c4,ix,ix0,lim⟩,n,v⟩

end Libp2p.PeerScore.X86_64
