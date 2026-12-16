import Proofs.StreamProposeX86_64App
import Proofs.StreamProposeX86_64Middle
namespace Libp2p.StreamPropose.X86_64
open X86 hiding Region
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {m n : Mem} {r : Rights} {b : Val} {s t u : Cpu} {q : Request}
open StreamQueue (Bytes Clear)
open StreamQueue.X86_64 (self weaken keep wordStable byteStable)

def Resume (b : Word) (s t : Cpu) (q : Request) :=
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+(if q.proposals = 0 then 85 else 119) ∧ t.regs.rax = status q ∧
  t.mem = result b s q ∧ Stable (owned s q) s.mem t.mem



theorem gossipResult (b : Word) (s t : Cpu) (q : StreamMsOut.Request)
    (mem : s.mem = t.mem) (p : StreamMsOut.X86_64.ptr s = StreamMsOut.X86_64.ptr t)
    (sp : s.regs.rsp = t.regs.rsp) :
    StreamMsOut.X86_64.result b s q = StreamMsOut.X86_64.result b t q := by
  unfold StreamMsOut.X86_64.result StreamQueue.X86_64.result StreamQueue.X86_64.spill StreamQueue.X86_64.triple StreamQueue.X86_64.pair
    StreamQueue.X86_64.slot StreamQueue.X86_64.frame
    StreamQueue.X86_64.ptr StreamQueue.X86_64.arg StreamQueue.X86_64.src
  unfold StreamMsOut.X86_64.queueState StreamMsOut.X86_64.prepared StreamMsOut.X86_64.packed StreamMsOut.X86_64.header StreamMsOut.X86_64.encoded
    StreamMsOut.X86_64.spill StreamMsOut.X86_64.slot StreamMsOut.X86_64.slice StreamMsOut.X86_64.pair  StreamMsOut.X86_64.frame
  unfold StreamMsOut.X86_64.ptr at p ⊢
  simp only [mem,sp,p]

theorem gossipCall (e : Boundary r b s q) (side : q.proposals = 0) (f : Fixed s t) (h : GossipArgs b s t q) :
    ∃ u, StreamMsOut.X86_64.Run r (b-528) t u q.gossip ∧ Resume b s u q := by
  obtain ⟨u,run,⟨abi,pc,sp,live⟩,val,mem,st⟩ := StreamMsOut.X86_64.verified (e.gossip side t h)
  obtain ⟨_,_,stack,lr,x,y,z,m⟩ := h
  erw [stack,slot,BitVec.sub_add_cancel] at sp
  unfold ptr at x
  simp only [Resume,status,result,if_pos side]
  refine ⟨u,run,⟨live,?_⟩,sp,pc.trans lr,val,?_,?_⟩
  · obtain ⟨a,c,d,g,i,j,k,l,o,p,w⟩ := abi
    simpa only [Kept,a,c,d,g,i,j,k,l,o,p,w] using f.2
  · rw [mem]
    exact gossipResult _ _ _ _ m x stack
  · have l : Stable (localBytes s) s.mem (gsState b s q).mem := by
      simpa [word,gsState] using localWord (headerStable b s q) (j:=0) (by decide) (b+85)
    intro a away
    have disjoint : ¬StreamMsOut.X86_64.owned t q.gossip a := by
      intro hit
      unfold StreamMsOut.X86_64.owned StreamMsOut.X86_64.localBytes StreamMsOut.X86_64.slot StreamMsOut.X86_64.frame StreamMsOut.X86_64.ptr at hit
      rw [stack,x] at hit
      apply away
      apply Or.inr
      rw [if_pos side]
      exact hit
    rw [st a disjoint,m]; exact l _ (fun h => away (.inl h))

theorem appResult (b : Word) (s t : Cpu) (q : StreamMsProto.Request)
    (mem : s.mem = t.mem) (p : StreamMsProto.X86_64.ptr s = StreamMsProto.X86_64.ptr t)
    (sp : s.regs.rsp = t.regs.rsp) :
    StreamMsProto.X86_64.result b s q = StreamMsProto.X86_64.result b t q := by
  unfold StreamMsProto.X86_64.result StreamQueue.X86_64.result StreamQueue.X86_64.spill StreamQueue.X86_64.triple StreamQueue.X86_64.pair
    StreamQueue.X86_64.slot StreamQueue.X86_64.frame
    StreamQueue.X86_64.ptr StreamQueue.X86_64.arg StreamQueue.X86_64.src
  unfold StreamMsProto.X86_64.queueState StreamMsProto.X86_64.prepared StreamMsProto.X86_64.packed StreamMsProto.X86_64.header StreamMsProto.X86_64.encoded
    StreamMsProto.X86_64.spill StreamMsProto.X86_64.slot StreamMsProto.X86_64.slice StreamMsProto.X86_64.pair  StreamMsProto.X86_64.frame
  unfold StreamMsProto.X86_64.ptr at p ⊢
  simp only [mem,sp,p]

theorem appCall (e : Boundary r b s q) (side : q.proposals ≠ 0) (f : Fixed s t) (h : AppArgs b s t q) :
    ∃ u, StreamMsProto.X86_64.Run r (b-400) t u q.app ∧ Resume b s u q := by
  obtain ⟨u,run,⟨abi,pc,sp,live⟩,val,mem,st⟩ := StreamMsProto.X86_64.verified (e.app side t h)
  obtain ⟨_,_,stack,lr,x,y,m⟩ := h
  erw [stack,slot,BitVec.sub_add_cancel] at sp
  unfold ptr at x
  simp only [Resume,status,result,if_neg side]
  refine ⟨u,run,⟨live,?_⟩,sp,pc.trans lr,val,?_,?_⟩
  · obtain ⟨a,c,d,g,i,j,k,l,o,p,w⟩ := abi
    simpa only [Kept,a,c,d,g,i,j,k,l,o,p,w] using f.2
  · rw [mem]
    exact appResult _ _ _ _ m x stack
  · have l : Stable (localBytes s) s.mem (appState b s q).mem := by
      simpa [word,appState] using localWord (appStable s q) (j:=0) (by decide) (b+119)
    intro a away
    have disjoint : ¬StreamMsProto.X86_64.owned t q.app a := by
      intro hit
      unfold StreamMsProto.X86_64.owned StreamMsProto.X86_64.localBytes StreamMsProto.X86_64.slot StreamMsProto.X86_64.frame StreamMsProto.X86_64.ptr at hit
      rw [stack,x] at hit
      apply away
      apply Or.inr
      rw [if_neg side]
      exact hit
    rw [st a disjoint,m]; exact l _ (fun h => away (.inl h))

end Libp2p.StreamPropose.X86_64
