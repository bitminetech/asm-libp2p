import Proofs.MeshRemoveX86_64Begin
import Proofs.ScoreMeshLeaveX86_64Equal
import Proofs.HeapFreeX86_64Memory
namespace Libp2p.MeshRemove.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 5100000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




variable {m n : Mem}


theorem resume (h : Entered b s t) :
    ScoreMeshLeave.X86_64.ret t = b+18 := by
  rw [ScoreMeshLeave.X86_64.ret,h.mem,h.stk,spills,write,readStored]

theorem childEntry (e : Boundary r b s q) (start : Entered b s t) :
    ScoreMeshLeave.X86_64.Boundary r (b+13056) t q.departure := by
  have d := spilled b s
  constructor
  all_goals try simp only [start.ip,start.live,start.mem,start.stk,start.now,start.scoring,
    start.cell,start.topic,start.flags,resume start]
  · unfold ScoreMeshLeave.X86_64.ImageLoaded
    rw [← e.childImage]
    apply List.map_congr_left
    intro i hi
    apply congrArg UInt8.ofBitVec
    exact d _ fun hz => (e.separate _ (.inl hz)).2.1 ⟨i,List.mem_range.mp hi,rfl⟩
  · exact e.childCode
  · have := e.upper; bv_omega
  · rw [BitVec.add_assoc]; exact e.exitPC
  · exact e.buffers.toBuffers
  · constructor
    · refine Eq.trans (kept d ?_) e.fields.fields.scoringValue
      exact fun a h l => (e.apart a l).2.2.2 h
    · refine Eq.trans (kept d ?_) e.fields.fields.used
      exact fun a h l => (e.apart a l).2.1 (subrange 0 (show 0+8 ≤ 456 by decide) (by simpa [word] using h))
    · refine Eq.trans (kept d ?_) e.fields.fields.flags
      exact fun a h l => (e.apart a l).2.1 (subrange 8 (by decide) h)
    · refine Eq.trans (kept d ?_) e.fields.fields.member
      exact fun a h l => (e.apart a l).1 (cell0 h)
    · refine Eq.trans (kept d ?_) e.fields.fields.now
      exact fun a h l => (e.apart a l).2.2.1 h
    · refine Eq.trans (kept d ?_) e.fields.fields.graft
      exact fun a h l => (e.apart a l).1 (subrange 8 (by decide) h)
    · refine Eq.trans (kept d ?_) e.fields.fields.activation
      exact fun a h l => (e.apart a l).2.1 (subrange 408 (by decide) h)
    · refine Eq.trans (kept d ?_) e.fields.fields.deliveries
      exact fun a h l => (e.apart a l).1 (subrange 32 (by decide) h)
    · refine Eq.trans (kept d ?_) e.fields.fields.threshold
      exact fun a h l => (e.apart a l).2.1 (subrange 392 (by decide) h)
    · refine Eq.trans (kept d ?_) e.fields.fields.failure
      exact fun a h l => (e.apart a l).1 (subrange 40 (by decide) h)

  · exact e.scoring
  · exact e.used
  · exact e.flags
  · exact e.member
  · exact e.now
  · exact e.graft
  · exact e.activation
  · exact e.deliveries
  · exact e.threshold
  · exact e.failure
  · exact e.writeFailure
  · exact e.rounding
  · exact e.gradual
  · exact e.masked
  · have := e.alignedStack; unfold frame; bv_omega
  · have := e.stackExtent; unfold frame; bv_omega
  · intro a h
    have hf : bytesAt (failure s) 8 a := by
      have v := h.2
      rw [start.cell] at v
      exact asRegion.mpr v
    have sep := e.separate _ (.inr (.inl hf))
    refine ⟨sep.2.1,fun hr => separate e (stackBase (asRegion.mpr hr)) (.inl hf),?_⟩
    intro v
    apply sep.1
    exact asRegion.mp (subrange 18 (show 18+1 ≤ 60 by decide) (asRegion.mpr v))
  · simpa [word] using (e.stack 0 (by decide)).1
  · exact e.resumePC
  · intro off h
    have lim : ∀ i ∈ ScoreMeshLeave.X86_64.offsets, i < 99 := by decide +kernel
    have := lim off h
    rw [BitVec.add_assoc]
    bv_omega

end Libp2p.MeshRemove.X86_64
