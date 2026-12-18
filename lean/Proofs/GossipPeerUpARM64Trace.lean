import Proofs.GossipPeerUpARM64Bound

namespace Libp2p.GossipPeerUp.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
open scoped Classical

variable {b : Word} {s t u v x y : State} {q : Request} {bytes : List Byte}

theorem sameRoute (len : q.stream.offer.bytes.length = bytes.length) :
    route (changeBytes q bytes) = route q := by
  have changed : opened (changeBytes q bytes) = opened q := by
    change StreamOpen.opened (StreamOpen.ARM64.changeBytes q.stream bytes) = _
    simp only [opened,StreamOpen.opened,StreamOpen.outcome,StreamOpen.ARM64.offerStatus len]
    rfl
  rw [route,route,changed]

theorem equalEvents {k : Block}
    (e : CallBoundary b s q) (f : CallBoundary b t (changeBytes q bytes))
    (hp : ptr s = ptr t) (ha : arg s = arg t) (hs : s.sp = t.sp)
    (len : q.stream.offer.bytes.length = bytes.length)
    (left : Piece b s q u x k) (right : Piece b t (changeBytes q bytes) v y k) :
    SameEvents b s t q (changeBytes q bytes) u v x y k := by
  have st : frame s = frame t := by unfold frame; rw [hs]

  cases k with
  | code path =>
    change path.map _ = path.map _
    apply List.map_congr_left
    intro j _
    simp only [event, hp, ha,  st]
    rfl
  | wipe =>
    obtain ⟨hu,el,_⟩ := left
    obtain ⟨hv,er,_⟩ := right
    have p : ptr u = ptr v := hu.state.trans (by rw [st]; exact hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [hp]; exact hv.input.symm)
    have jobs : Zero.ARM64.descriptor u = Zero.ARM64.descriptor v :=
      (jobAtCall e hu).trans (jobAtCall f hv).symm
    exact Zero.ARM64.equal.publicTrace _ _ _ _ _ el er jobs p key
  | lookup =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [ha]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    obtain ⟨_,_,_,_,same⟩ := DwRing.ARM64.equal.publicTrace _ _ _ el er pp key (hu.ret.trans hv.ret.symm) dest
    exact same
  | attempt =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    have sp := hu.sp.trans (st.trans hv.sp.symm)
    unfold StreamOpen.ARM64.Run at runr
    change StreamOpen.ARM64.Chain (b+49568) v (StreamOpen.ARM64.changeBytes q.stream bytes) v y
      (StreamOpen.ARM64.route (StreamOpen.ARM64.changeBytes q.stream bytes)) at runr
    rw [StreamOpen.ARM64.sameRoute len] at runr
    exact StreamOpen.ARM64.matched pp key dest sp len runl runr
  | resolve =>
    obtain ⟨⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    obtain ⟨_,_,_,_,same⟩ := StreamIndex.ARM64.equal.publicTrace _ _ _ el er pp key (hu.ret.trans hv.ret.symm) dest
    exact same
theorem matched {ks : List Block}
    (e : CallBoundary b s q) (f : CallBoundary b t (changeBytes q bytes))
    (hp : ptr s = ptr t) (ha : arg s = arg t) (hs : s.sp = t.sp)
    (len : q.stream.offer.bytes.length = bytes.length)
    (left : Chain b s q u x ks) (right : Chain b t (changeBytes q bytes) v y ks) :
    Matched b s t q (changeBytes q bytes) u v x y ks := by
  induction ks generalizing u v with
  | nil => exact ⟨left,right⟩
  | cons k ks ih =>
    obtain ⟨j,l,ls⟩ := left
    obtain ⟨w,d,ds⟩ := right
    exact ⟨j,w,l,d,equalEvents e f hp ha hs len l d,ih ls ds⟩

end Libp2p.GossipPeerUp.ARM64
