import Proofs.GSSendSubARM64Call
namespace Libp2p.GSSendSub.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

def work (s : State) (q : Request) (x : Word) :=
  innerBytes s x ∨ stateBytes s q x ∨ Contains (arg s) 40 x

theorem workInside (s : State) (q : Request) (x : Word) (h : work s q x) : footprint s q x := by
  rcases h with z|z|z
  · exact .inr z
  · exact .inl (.inr (.inl z))
  · exact .inl (.inr (.inr (by
      obtain ⟨⟨i,hi⟩,rfl⟩ := z
      exact ⟨⟨i,by omega⟩,rfl⟩)))

theorem fullImage (e : CallBoundary b s q) {m : Memory} (h : Stable (footprint s q) s.mem m) :
    HasImage b m :=
  image_transport e.code fun j => h.2.2.2 _ fun a => (e.separate _ a).1 ⟨j,rfl⟩

theorem submittedStable (b : Word) (s : State) (q : Request) :
    Stable (footprint s q) s.mem (submitted b s q) :=
  widen (submittedOk b s q) (fun x h => .inl (inside s q x h))

structure Reserved (b : Word) (s : State) (q : Request) : Prop where
  stable : Stable (work s q) (submitted b s q) (allocated b s q)
  placeRead : peek (allocated b s q) ((arg s)+8) = place q
  chunkRead : peek (allocated b s q) (arg s) = GSRpc.chunk (rpc q)

theorem Reserved.full (h : Reserved b s q) : Stable (footprint s q) s.mem (allocated b s q) :=
  thenWrite (submittedStable b s q) (widen h.stable (workInside s q))

theorem Reserved.peer (e : CallBoundary b s q) (h : Reserved b s q) :
    peek (allocated b s q) ((arg s)+40) = word q.push.peer := by
  refine (kept h.stable ?_).trans (held e)
  intro x hx
  have req := requestRange (j:=40) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨⟨j,hj⟩,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem Reserved.topic (e : CallBoundary b s q) (h : Reserved b s q) :
    peek (allocated b s q) ((arg s)+48) = q.topic := by
  refine (kept h.stable ?_).trans (topicHeld e)
  intro x hx
  have req := requestRange (j:=48) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨⟨j,hj⟩,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem Reserved.wants (e : CallBoundary b s q) (h : Reserved b s q) :
    peek (allocated b s q) ((arg s)+64) = flag (wants q) := by
  refine (kept h.stable ?_).trans (wantsHeld e)
  intro x hx
  have req := requestRange (j:=64) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨⟨j,hj⟩,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem Reserved.sends (e : CallBoundary b s q) (h : Reserved b s q) :
    peek (allocated b s q) ((arg s)+72) = flag (sends q) := by
  refine (kept h.stable ?_).trans (sendsHeld e)
  intro x hx
  have req := requestRange (j:=72) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨⟨j,hj⟩,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem Reserved.inner (e : CallBoundary b s q) (h : Reserved b s q) :
    peek (allocated b s q) ((arg s)+56) = inner q := by
  refine (kept h.stable ?_).trans (innerHeld e)
  intro x hx
  have req := requestRange (j:=56) (by decide) hx
  rintro (z|z|z)
  · exact (e.inner x z).2.2 req
  · exact e.unaliased x (.inr z) req
  obtain ⟨⟨i,hi⟩,rfl⟩ := hx
  obtain ⟨⟨j,hj⟩,he⟩ := z
  simp only [BitVec.add_assoc,BitVec.add_right_inj] at he
  bv_omega

theorem received {q : GSRpc.Request} (e : GSRpc.ARM64.CallBoundary b s q) :
    peek (GSRpc.ARM64.result s q) ((arg s)+8) = GSRpc.place q ∧
    peek (GSRpc.ARM64.result s q) (arg s) = GSRpc.chunk q := by
  rw [←GSRpc.ARM64.doneEq]
  refine ⟨readWordWrite _ _ _,?_⟩
  refine (freshWord (m:=GSRpc.ARM64.encoded s q) (x:=(arg s)) (y:=(arg s)+8) (GSRpc.place q) ?_).trans ?_
  · exact fun _ h => apart (p:=(arg s)) (i:=0) (j:=8) (by decide) (by decide) (by decide)
      (by simpa [word,GSRpc.word,GSAlloc.word] using h)
  refine (kept (GSRpc.ARM64.encodedOk e) ?_).trans (GSRpc.ARM64.receipt e)
  exact fun x hx hz => e.unaliased x (.inr hz) (GSRpc.ARM64.baseRange hx)

theorem reserved (a : Args s t (b+51488) (b+104) (submitted b s q)) (h : GSRpc.ARM64.CallBoundary (b+51488) t (rpc q)) :
    GSRpc.ARM64.result t (rpc q) = allocated b s q ∧ Reserved b s q := by
  have out : GSRpc.ARM64.result t (rpc q) = allocated b s q := by
    unfold GSRpc.ARM64.result GSRpc.ARM64.spills GSRpc.ARM64.frame allocated reserve
    simp only [GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.stack,a.fp,a.link,a.memory,a.state,a.request,submitted]
  have st := GSRpc.ARM64.finalOk h
  have data := received h
  rw [a.memory,out] at st
  rw [out,a.request] at data
  refine ⟨out,?_,data.1,data.2⟩
  apply widen st
  simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,
    GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack]
  exact fun _ z => z

end Libp2p.GSSendSub.ARM64
