import Proofs.OnOpenStreamARM64Bound

namespace Libp2p.OnOpenStream.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
open scoped Classical

variable {b : Word} {s t u v x y : State} {q : Request} {bytes : List Byte}

local instance tracePlacement : Peer.ARM64.Placement := peerPlacement

theorem sameRoute (len : q.stream.offer.bytes.length = bytes.length) :
    route (changeBytes q bytes) = route q := by
  have changed : opened (changeBytes q bytes) = opened q := by
    change StreamOpen.opened (StreamOpen.ARM64.changeBytes q.stream bytes) = _
    simp only [opened,StreamOpen.opened,StreamOpen.outcome,StreamOpen.ARM64.offerStatus len]
    rfl
  simp only [route,heapRoute,streamRoute,changed]
  rfl


private theorem jobEq (a b : Copy.WordJob) (h : a.toJob = b.toJob) : a = b := by
  cases a; cases b
  simp only [Copy.WordJob.toJob,Copy.Job.mk.injEq,BitVec.toNat_inj] at h
  simp only [Copy.WordJob.mk.injEq]
  exact h

theorem firstKey (e : CallBoundary b s q) (args : lookupArgs b s u) :
    Memory.read64 u.mem (arg u) = q.handle := by
  rw [args.1.mem,args.1.input]
  exact (headerRead e (firstSafe b s q) 16 (by omega)).trans e.fields.handle

theorem firstRow (e : CallBoundary b s q) (args : lookupArgs b s u)
    (ok : Slot.low32 q.handle < Slot.countWord (Peer.slotTable q.peers)) :
    Memory.read64 u.mem (ptr u+Slot.offsetWord (Peer.slotTable q.peers) q.handle) =
      q.headers (q.peers.start+(Slot.low32 q.handle).toNat*184) := by
  rw [args.1.mem,args.1.state]
  have lt : (Slot.low32 q.handle).toNat < q.peers.count := by
    have h := BitVec.lt_def.mp ok
    have small := e.valid.peers.countLimit
    change (Slot.low32 q.handle).toNat < (word q.peers.count).toNat at h
    simp only [word,BitVec.toNat_ofNat] at h
    omega
  have ix : Slot.offsetWord (Peer.slotTable q.peers) q.handle =
      word (q.peers.start+(Slot.low32 q.handle).toNat*184) := by
    simp only [word,BitVec.ofNat_add,BitVec.ofNat_mul,BitVec.ofNat_toNat]
    rfl
  rw [ix]
  have fit := e.valid.peers.inState
  unfold Peer.stride at fit
  exact (earlyRead e (firstImage b s) _ (by omega)).trans (e.fields.headers _ lt)

theorem equalEvents {k : Block}
    (e : CallBoundary b s q) (f : CallBoundary b t (changeBytes q bytes))
    (hp : ptr s = ptr t) (ha : arg s = arg t) (ho : out s = out t) (hs : s.sp = t.sp)
    (len : q.stream.offer.bytes.length = bytes.length)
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
  | lookup =>
    obtain ⟨args,el,_⟩ := left
    obtain ⟨args',er,_⟩ := right
    have hu := args.1
    have hv := args'.1
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [ha]; exact hv.input.symm)
    have dest : out u = out v := args.2.trans (by rw [st]; exact args'.2.symm)
    have sp := hu.sp.trans (st.trans hv.sp.symm)
    have k1 := firstKey e args
    have k2 := firstKey f args'
    have handles : Memory.read64 u.mem (arg u) = Memory.read64 v.mem (arg v) := k1.trans k2.symm
    have headers : Slot.low32 (Memory.read64 u.mem (arg u)) < Slot.countWord (Peer.slotTable q.peers) →
        Memory.read64 u.mem (ptr u + Slot.offsetWord (Peer.slotTable q.peers) (Memory.read64 u.mem (arg u))) =
        Memory.read64 v.mem (ptr v + Slot.offsetWord (Peer.slotTable q.peers) (Memory.read64 v.mem (arg v))) := by
      rw [k1,k2]
      intro h
      exact (firstRow e args h).trans (firstRow f args' h).symm
    obtain ⟨_,_,_,_,same⟩ := Peer.ARM64.equal.publicTrace _ _ _ _ _ el er pp key dest sp handles headers
    exact same
  | allocate =>
    obtain ⟨⟨hu,thirdu⟩,el,_⟩ := left
    obtain ⟨⟨hv,thirdv⟩,er,_⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    obtain ⟨_,_,_,_,same⟩ := HeapAlloc.ARM64.equal.publicTrace _ _ _ _ el er pp key dest
    exact same
  | copy =>
    obtain ⟨sel,⟨hu,thirdu⟩,el,_⟩ := left
    obtain ⟨sel',⟨hv,thirdv⟩,er,_⟩ := right
    have pp : ptr u = ptr v := hu.state.trans (by rw [st]; exact hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [ha]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [hp]; exact thirdv.symm)
    have jobs := jobEq _ _ ((jobRead e sel.1 hu.state hu.mem).trans (jobRead f sel'.1 hv.state hv.mem).symm)
    obtain ⟨_,_,_,_,same⟩ := Copy.ARM64.equal.publicTrace _ _ _ _ _ _ _ el er jobs pp key dest
    exact same
  | attempt =>
    obtain ⟨_,⟨hu,thirdu⟩,el,runl⟩ := left
    obtain ⟨_,⟨hv,thirdv⟩,er,runr⟩ := right
    have pp := hu.state.trans (hp.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    have dest : out u = out v := thirdu.trans (by rw [st]; exact thirdv.symm)
    have sp := hu.sp.trans (st.trans hv.sp.symm)
    unfold StreamOpen.ARM64.Run at runr
    change StreamOpen.ARM64.Chain (b+7168) v (StreamOpen.ARM64.changeBytes q.stream bytes) v y
      (StreamOpen.ARM64.route (StreamOpen.ARM64.changeBytes q.stream bytes)) at runr
    rw [StreamOpen.ARM64.sameRoute len] at runr
    exact StreamOpen.ARM64.matched pp key dest sp len runl runr
  | notify =>
    obtain ⟨_,hu,el,_⟩ := left
    obtain ⟨_,hv,er,_⟩ := right
    have pp := hu.state.trans (ho.trans hv.state.symm)
    have key : arg u = arg v := hu.input.trans (by rw [st]; exact hv.input.symm)
    obtain ⟨_,_,_,_,same⟩ := ActionReserve.ARM64.equal.publicTrace _ _ _ _ _ el er ⟨rfl,rfl,rfl,rfl⟩ pp key
    exact same

theorem matched {ks : List Block}
    (e : CallBoundary b s q) (f : CallBoundary b t (changeBytes q bytes))
    (hp : ptr s = ptr t) (ha : arg s = arg t) (ho : out s = out t) (hs : s.sp = t.sp)
    (len : q.stream.offer.bytes.length = bytes.length)
    (left : Chain b s q u x ks) (right : Chain b t (changeBytes q bytes) v y ks) :
    Matched b s t q (changeBytes q bytes) u v x y ks := by
  induction ks generalizing u v with
  | nil => exact ⟨left,right⟩
  | cons k ks ih =>
    obtain ⟨j,l,ls⟩ := left
    obtain ⟨w,d,ds⟩ := right
    exact ⟨j,w,l,d,equalEvents e f hp ha ho hs len l d,ih ls ds⟩

end Libp2p.OnOpenStream.ARM64
