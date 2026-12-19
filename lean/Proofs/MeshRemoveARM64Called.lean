import Proofs.ScoreMeshLeaveARM64Equal
import Proofs.MeshRemoveARM64Begin
namespace Libp2p.MeshRemove.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)


theorem childEntry (e : CallBoundary b s q) (start : Entered b s t) :
    ScoreMeshLeave.ARM64.CallBoundary (b+12080) t q.departure := by
  have d := spilled s
  have cell : t.readReg64 .x0 = ptr s := start.cell
  have topic : t.readReg64 .x1 = arg s := start.topic
  have aligned := loaded e (widen d (fun _ => Or.inl)) ⟨4, by decide⟩
  constructor
  all_goals try simp only [start.ip,start.running,start.mem,start.stk,start.now,start.scoring,start.link,cell,topic]
  · exact ScoreMeshLeave.ARM64.image_transport e.child fun j =>
      d.2.2.2 _ fun h => (e.separate _ (.inl h)).2.1 ⟨j,rfl⟩
  · have := e.extent; bv_omega
  · exact alignment e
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
  · exact d.2.1 _ _ e.scoring
  · exact d.2.1 _ _ e.used
  · exact d.2.1 _ _ e.flags
  · exact d.2.1 _ _ e.member
  · exact d.2.1 _ _ e.now
  · exact d.2.1 _ _ e.graft
  · exact d.2.1 _ _ e.activation
  · exact d.2.1 _ _ e.deliveries
  · exact d.2.1 _ _ e.threshold
  · exact d.2.1 _ _ e.failure

  · exact (d.2.2.1 _ _).trans e.writeFailure
  · intro a h
    have hf : Contains (failure s) 8 a := by
      have v := h.2
      rw [cell] at v
      exact v
    have sep := e.separate _ (.inr (.inl hf))
    exact ⟨sep.2.1,fun v => sep.1 (subrange 16 (by decide) v)⟩
  · intro i
    simp only [BitVec.add_assoc,ne_eq,BitVec.add_right_inj]
    have := i.isLt
    unfold ScoreMeshLeave.word
    bv_omega
  · exact aligned.2.1
  · exact aligned.1

end Libp2p.MeshRemove.ARM64
