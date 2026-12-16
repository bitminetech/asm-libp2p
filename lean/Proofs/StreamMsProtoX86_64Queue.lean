import Proofs.StreamMsProtoX86_64Middle
namespace Libp2p.StreamMsProto.X86_64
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
  Fixed s t ∧ t.regs.rsp = frame s ∧ t.rip = b+112 ∧ t.regs.rax = status q ∧
  t.mem = result b s q ∧ Stable (owned s q) s.mem t.mem


theorem queue (e : Boundary r b s q) (f : Fixed s t) (h : QueueArgs b s t q) :
    ∃ u, StreamQueue.X86_64.Run r (b+72896) t u q.queue ∧ Resume b s u q := by
  obtain ⟨u,run,⟨abi,pc,sp,live⟩,val,mem,st⟩ := StreamQueue.X86_64.verified (e.queue t h)
  obtain ⟨_,_,stack,lr,x,y,z,m,_⟩ := h
  erw [stack,slot,BitVec.sub_add_cancel] at sp
  refine ⟨u,run,⟨live,?_⟩,sp,pc.trans lr,val,?_,?_⟩
  · obtain ⟨a,c,d,g,i,j,k,l,o,p,w⟩ := abi
    simpa only [Kept,a,c,d,g,i,j,k,l,o,p,w] using f.2
  · rw [mem,result]
    unfold StreamQueue.X86_64.result StreamQueue.X86_64.spill StreamQueue.X86_64.triple
      StreamQueue.X86_64.pair StreamQueue.X86_64.slot StreamQueue.X86_64.frame
      StreamQueue.X86_64.ptr StreamQueue.X86_64.arg StreamQueue.X86_64.src
    unfold ptr at x
    unfold arg at y
    unfold src at z
    rw [stack,x,y,z,m]; rfl
  · have l := preparedStable b s e.valid
    intro a away
    have disjoint : ¬StreamQueue.X86_64.owned t q.queue a := by
      intro hit
      unfold StreamQueue.X86_64.owned StreamQueue.X86_64.localBytes StreamQueue.X86_64.slot
        StreamQueue.X86_64.frame StreamQueue.X86_64.ptr StreamQueue.X86_64.arg at hit
      unfold ptr at x
      unfold arg at y
      rw [stack,x,y,show slot s - 56#64 - 8#64 = slot s - 64#64 by bv_omega] at hit
      exact away (.inr hit)
    rw [st a disjoint,m]; exact l _ (fun g => away (.inl g))

end Libp2p.StreamMsProto.X86_64
