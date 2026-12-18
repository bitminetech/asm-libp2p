import Proofs.StreamOpenX86_64Bound

namespace Libp2p.StreamOpen.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
open scoped Classical

variable {r : Rights} {b : Word} {s t u v x y : Cpu} {q : Request} {bytes : List Byte}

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
    (hp : ptr s = ptr t) (ha : arg s = arg t) (ho : out s = out t) (hs : s.regs.rsp = t.regs.rsp)
    (len : q.offer.bytes.length = bytes.length)
    (left : Piece r b s q u x k) (right : Piece r b t (changeBytes q bytes) v y k) :
    SameEvents r b s t q (changeBytes q bytes) u v x y k := by
  have st : frame s = frame t := by unfold frame; rw [hs]
  have linkEq : link s = link t := by unfold link; rw [st]
  cases k with
  | code path =>
    change path.map _ = path.map _
    apply List.map_congr_left
    intro j _
    simp only [event, hp, ha, ho, hs, linkEq, st]
    rfl
  | alloc =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    obtain ⟨_,_,_,_,same⟩ := StreamNew.X86_64.equal.publicTrace _ _ _ _ (create q) (create q)
      el er ⟨rfl,rfl,rfl⟩ rfl rfl rfl pp key dest sp
    exact same
  | greet =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have src := thirdu.trans thirdv.symm
    obtain ⟨a₁,a₂,a₃,a₄,x',b₁,b₂,b₃,b₄,y',l,d,same⟩ :=
      StreamMsOut.X86_64.equal.publicTrace _ _ _ _ (hello q) header el rfl src er pp key sp
    cases StreamMsOut.X86_64.unique runl ⟨_,_,_,_,l⟩
    cases StreamMsOut.X86_64.unique runr ⟨_,_,_,_,d⟩
    exact ⟨_,_,_,_,_,_,_,_,l,d,same⟩
  | offer =>
    obtain ⟨hu,el,runl⟩ := left
    obtain ⟨hv,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    exact StreamPropose.X86_64.equal.publicTrace _ _ _ _ q.offer bytes el len er pp key sp
  | dispose =>
    obtain ⟨hu,el,runl⟩ := left
    obtain ⟨hv,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    obtain ⟨x',y',records,l,d,same⟩ := StreamFree.X86_64.equal.publicTrace _ _ _ _ q.cleanup q.cleanup
      el er ⟨pp,key,sp,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    cases StreamFree.X86_64.chainUnique runl l
    cases StreamFree.X86_64.chainUnique runr d
    exact ⟨records,same⟩
  | drop =>
    obtain ⟨hu,el,runl⟩ := left
    obtain ⟨hv,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    have key : arg u = arg v := hu.input.trans (by rw [ha]; exact hv.input.symm)
    obtain ⟨_,_,_,_,same⟩ := HeapFree.X86_64.equal.publicTrace _ _ _ _ q.unused el er pp key sp
    exact same

theorem matched {ks : List Block}
    (hp : ptr s = ptr t) (ha : arg s = arg t) (ho : out s = out t) (hs : s.regs.rsp = t.regs.rsp)
    (len : q.offer.bytes.length = bytes.length)
    (left : Chain r b s q u x ks) (right : Chain r b t (changeBytes q bytes) v y ks) :
    Matched r b s t q (changeBytes q bytes) u v x y ks := by
  induction ks generalizing u v with
  | nil => exact ⟨left,right⟩
  | cons k ks ih =>
    obtain ⟨j,l,ls⟩ := left
    obtain ⟨w,d,ds⟩ := right
    exact ⟨j,w,l,d,equalEvents hp ha ho hs len l d,ih ls ds⟩

end Libp2p.StreamOpen.X86_64
