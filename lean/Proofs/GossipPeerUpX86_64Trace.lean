import Proofs.GossipPeerUpX86_64Bound

namespace Libp2p.GossipPeerUp.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
open scoped Classical

variable {r : Rights} {b : Word} {s t u v x y : Cpu} {q : Request} {bytes : List Byte}

theorem sameRoute (len : q.stream.offer.bytes.length = bytes.length) :
    route (changeBytes q bytes) = route q := by
  have changed : opened (changeBytes q bytes) = opened q := by
    change StreamOpen.opened (StreamOpen.X86_64.changeBytes q.stream bytes) = _
    simp only [opened,StreamOpen.opened,StreamOpen.outcome,StreamOpen.X86_64.offerStatus len]
    rfl
  rw [route,route,changed]

theorem equalEvents {k : Block}
    (e : Boundary r b s q) (f : Boundary r b t (changeBytes q bytes))
    (hp : ptr s = ptr t) (ha : arg s = arg t) (hs : s.regs.rsp = t.regs.rsp)
    (len : q.stream.offer.bytes.length = bytes.length)
    (left : Piece r b s q u x k) (right : Piece r b t (changeBytes q bytes) v y k) :
    SameEvents r b s t q (changeBytes q bytes) u v x y k := by
  have st : frame s = frame t := by unfold frame; rw [hs]
  have linkEq : link s = link t := by unfold link; rw [st]
  cases k with
  | code path =>
    change path.map _ = path.map _
    apply List.map_congr_left
    intro j _
    simp only [event, hp, ha, hs, linkEq, st]
    rfl
  | wipe =>
    obtain ⟨hu,el,_⟩ := left
    obtain ⟨hv,er,_⟩ := right
    have p : ptr u = ptr v := hu.state.trans (by rw [st]; exact hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [hp]; exact hv.input.symm)
    have jobs : Zero.X86_64.descriptor u = Zero.X86_64.descriptor v :=
      (jobAtCall e hu).trans (jobAtCall f hv).symm
    exact Zero.X86_64.equal.publicTrace _ _ _ _ _ el er jobs p key (hu.sp.trans (linkEq.trans hv.sp.symm))
  | lookup =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [ha]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    obtain ⟨_,_,_,_,same⟩ := DwRing.X86_64.equal.publicTrace _ _ _ el er pp key sp (hu.ret.trans hv.ret.symm) dest
    exact same
  | attempt =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    unfold StreamOpen.X86_64.Run at runr
    change StreamOpen.X86_64.Chain r (b+54800) v (StreamOpen.X86_64.changeBytes q.stream bytes) v y
      (StreamOpen.X86_64.route (StreamOpen.X86_64.changeBytes q.stream bytes)) at runr
    rw [StreamOpen.X86_64.sameRoute len] at runr
    exact StreamOpen.X86_64.matched pp key dest sp len runl runr
  | resolve =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    have sp := hu.sp.trans (linkEq.trans hv.sp.symm)
    obtain ⟨_,_,_,_,same⟩ := StreamIndex.X86_64.equal.publicTrace _ _ _ el er pp key sp (hu.ret.trans hv.ret.symm) dest
    exact same
theorem matched {ks : List Block}
    (e : Boundary r b s q) (f : Boundary r b t (changeBytes q bytes))
    (hp : ptr s = ptr t) (ha : arg s = arg t) (hs : s.regs.rsp = t.regs.rsp)
    (len : q.stream.offer.bytes.length = bytes.length)
    (left : Chain r b s q u x ks) (right : Chain r b t (changeBytes q bytes) v y ks) :
    Matched r b s t q (changeBytes q bytes) u v x y ks := by
  induction ks generalizing u v with
  | nil => exact ⟨left,right⟩
  | cons k ks ih =>
    obtain ⟨j,l,ls⟩ := left
    obtain ⟨w,d,ds⟩ := right
    exact ⟨j,w,l,d,equalEvents e f hp ha hs len l d,ih ls ds⟩

end Libp2p.GossipPeerUp.X86_64
