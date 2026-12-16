import Proofs.GSSendPartialARM64Init
namespace Libp2p.GSSendPartial.ARM64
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

theorem reserveBoundary (e : CallBoundary b s q) (a : Args s t (b+7472) (b+84) (submitted b s q))
    (st : Stable (footprint s q) s.mem t.mem)
    (fields : GSRpc.Inputs (peek (submitted b s q)) (ptr s) (arg s) (rpc q))
    (v : GSRpc.Valid (rpc q)) :
    GSRpc.ARM64.CallBoundary (b+7472) t (rpc q) := by
  have env := e.reserveLayout
  have im := image_transport e.code (n:=t.mem) fun j =>
    st.2.2.2 _ fun h => (e.separate _ h).1 ⟨j,rfl⟩
  refine ⟨GSRpc.ARM64.image_transport env.code (fun j => st.2.2.2 _ fun h => (e.separate _ h).2.1 ⟨j,rfl⟩),
    GSAlloc.ARM64.image_transport env.callee (fun j => st.2.2.2 _ fun h => (e.separate _ h).2.2.1 ⟨j,rfl⟩),
    env.codeExtent,
    env.codeStart,
    a.pc,
    a.live,
    v,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · change GSRpc.Inputs (peek t.mem) (ptr t) (arg t) (rpc q)
    rw [a.memory,a.state,a.request]
    exact fields
  · intro i hi ok
    change t.mem.canRead (arg t+word i) 8 = true ∧ t.mem.canWrite (arg t+word i) 8 = true
    rw [a.request]
    have g := env.request i hi ok
    exact ⟨st.2.1 _ _ g.1,(st.2.2.1 _ _).trans g.2⟩
  · intro nz i hi
    change t.mem.canWrite (GSRpc.start (ptr t) (rpc q)+word i) 1 = true
    rw [a.state]
    exact (st.2.2.1 _ _).trans (env.headerWrite nz i hi)
  · intro i hi
    change t.mem.canRead (ptr t+word i) 8 = true ∧ t.mem.canWrite (ptr t+word i) 8 = true
    rw [a.state]
    have g := env.rights i hi
    exact ⟨st.2.1 _ _ g.1,(st.2.2.1 _ _).trans g.2⟩
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.requestSpan
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.requestAlignment
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.stateSpan
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.stateAlignment
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.stackAlignment
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.stackExtent
  · intro i hi
    unfold GSRpc.ARM64.frame
    rw [a.stack]
    have g := env.stack i hi
    exact ⟨st.2.1 _ _ g.1,(st.2.2.1 _ _).trans g.2⟩
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.disjoint
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.unaliased
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.separate
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.returnOutside
  · rw [a.link]; exact (im ⟨21,by decide⟩).2.1
  · simp only [GSRpc.ARM64.owned,GSRpc.ARM64.stateBytes,GSRpc.ARM64.localBytes,GSRpc.ARM64.frame,GSRpc.ARM64.requestBytes,GSRpc.ARM64.ptr,GSRpc.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.returnAlignment

theorem publishBoundary (e : CallBoundary b s q) (a : Args s t (b-44448) (b+232) (offered b s q))
    (st : Stable (footprint s q) s.mem t.mem)
    (fields : GSPush.Inputs (peek (offered b s q)) (ptr s) (arg s) q.push)
    (v : GSPush.Valid q.push) :
    GSPush.ARM64.CallBoundary (b-44448) t q.push := by
  have env := e.publishLayout
  have im := image_transport e.code (n:=t.mem) fun j =>
    st.2.2.2 _ fun h => (e.separate _ h).1 ⟨j,rfl⟩
  refine ⟨GSPush.ARM64.image_transport env.code (fun j => st.2.2.2 _ fun h => (e.separate _ h).2.2.2.1 ⟨j,rfl⟩),
    HeapFree.ARM64.image_transport env.callee (fun j => st.2.2.2 _ fun h => (e.separate _ h).2.2.2.2.1 ⟨j,rfl⟩),
    env.codeExtent,
    env.codeStart,
    a.pc,
    a.live,
    v,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_,
    ?_⟩
  · change GSPush.Inputs (peek t.mem) (ptr t) (arg t) q.push
    rw [a.memory,a.state,a.request]
    exact fields
  · change t.mem.canRead (arg t) 8 = true
    rw [a.request]
    exact st.2.1 _ _ env.request
  · change t.mem.canRead (arg t+8) 8 = true
    rw [a.request]
    exact st.2.1 _ _ env.peerRead
  · change t.mem.canWrite (arg t+8) 8 = true
    rw [a.request]
    exact (st.2.2.1 _ _).trans env.peerWrite
  · intro i hi
    change t.mem.canRead (ptr t+word i) 8 = true ∧ t.mem.canWrite (ptr t+word i) 8 = true
    rw [a.state]
    have g := env.rights i hi
    exact ⟨st.2.1 _ _ g.1,(st.2.2.1 _ _).trans g.2⟩
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.requestSpan
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.requestAlignment
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.stateSpan
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.stateAlignment
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.stackAlignment
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.stackExtent
  · intro i hi
    unfold GSPush.ARM64.frame
    rw [a.stack]
    have g := env.stack i hi
    exact ⟨st.2.1 _ _ g.1,(st.2.2.1 _ _).trans g.2⟩
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.disjoint
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.unaliased
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.separate
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.returnOutside
  · rw [a.link]; exact (im ⟨58,by decide⟩).2.1
  · simp only [GSPush.ARM64.owned,GSPush.ARM64.stateBytes,GSPush.ARM64.localBytes,GSPush.ARM64.frame,GSPush.ARM64.ptr,GSPush.ARM64.arg,a.state,a.request,a.stack,a.link]
    exact env.returnAlignment

end Libp2p.GSSendPartial.ARM64
