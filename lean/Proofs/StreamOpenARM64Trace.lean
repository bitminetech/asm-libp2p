import Proofs.StreamOpenARM64Bound

namespace Libp2p.StreamOpen.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
open scoped Classical

variable {b : Word} {s t u v x y : State} {q : Request} {bytes : List Byte}

theorem offerStatus (len : q.offer.bytes.length = bytes.length) :
    StreamPropose.status (changeBytes q bytes).offer = StreamPropose.status q.offer := by
  simp [StreamPropose.status, changeBytes, StreamPropose.Request.gossip, StreamPropose.Request.app,
    StreamMsProto.status, StreamMsProto.Request.queue, StreamMsProto.Request.frame,
    StreamMsProto.Request.slice, MsProtoPut.reference, MsProtoPut.Request.length,
    MsProtoPut.Request.count, StreamQueue.status, StreamQueue.Request.count, StreamQueue.Request.offset,
    StreamPropose.Request.entry, StreamPropose.Request.message, StreamPropose.Request.version, len]

theorem sameRoute (len : q.offer.bytes.length = bytes.length) :
    route (changeBytes q bytes) = route q := by
  simp only [route,selectedRoute,proposalRoute,cleanupRoute,offerStatus len]
  rfl

theorem equalEvents {k : Block}
    (hp : ptr s = ptr t) (ha : arg s = arg t) (ho : out s = out t) (hs : s.sp = t.sp)
    (len : q.offer.bytes.length = bytes.length)
    (left : Piece b s q u x k) (right : Piece b t (changeBytes q bytes) v y k) :
    SameEvents b s t q (changeBytes q bytes) u v x y k := by
  have st : frame s = frame t := by unfold frame; rw [hs]

  cases k with
  | code path =>
    change path.map _ = path.map _
    apply List.map_congr_left
    intro j _
    simp only [event, hp, ha, ho,  st]
    rfl
  | alloc =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (st.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    obtain ⟨_,_,_,_,same⟩ := StreamNew.ARM64.equal.publicTrace _ _ _ (create q) (create q)
      el er ⟨rfl,rfl,rfl⟩ rfl rfl rfl pp key dest sp
    exact same
  | greet =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (st.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have src := thirdu.trans thirdv.symm
    obtain ⟨a₁,a₂,a₃,a₄,x',b₁,b₂,b₃,b₄,y',l,d,same⟩ :=
      StreamMsOut.ARM64.equal.publicTrace _ _ _ (hello q) header el rfl src er pp key sp
    cases StreamMsOut.ARM64.unique runl ⟨_,_,_,_,l⟩
    cases StreamMsOut.ARM64.unique runr ⟨_,_,_,_,d⟩
    exact ⟨_,_,_,_,_,_,_,_,l,d,same⟩
  | offer =>
    obtain ⟨hu,el,runl⟩ := left
    obtain ⟨hv,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (st.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    exact StreamPropose.ARM64.equal.publicTrace _ _ _ q.offer bytes el len er pp key sp
  | dispose =>
    obtain ⟨hu,el,runl⟩ := left
    obtain ⟨hv,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (st.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    obtain ⟨x',y',records,l,d,same⟩ := StreamFree.ARM64.equal.publicTrace _ _ _ q.cleanup q.cleanup
      el er ⟨pp,key,sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    cases StreamFree.ARM64.chainUnique runl l
    cases StreamFree.ARM64.chainUnique runr d
    exact ⟨records,same⟩
  | drop =>
    obtain ⟨hu,el,runl⟩ := left
    obtain ⟨hv,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (st.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [ha]; exact hv.input.symm)
    obtain ⟨_,_,_,_,same⟩ := HeapFree.ARM64.equal.publicTrace _ _ _ q.unused el er pp key
    exact same

theorem matched {ks : List Block}
    (hp : ptr s = ptr t) (ha : arg s = arg t) (ho : out s = out t) (hs : s.sp = t.sp)
    (len : q.offer.bytes.length = bytes.length)
    (left : Chain b s q u x ks) (right : Chain b t (changeBytes q bytes) v y ks) :
    Matched b s t q (changeBytes q bytes) u v x y ks := by
  induction ks generalizing u v with
  | nil => exact ⟨left,right⟩
  | cons k ks ih =>
    obtain ⟨j,l,ls⟩ := left
    obtain ⟨w,d,ds⟩ := right
    exact ⟨j,w,l,d,equalEvents hp ha ho hs len l d,ih ls ds⟩

end Libp2p.StreamOpen.ARM64
