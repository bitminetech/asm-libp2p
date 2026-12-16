import Proofs.GSSendExtARM64Check
namespace Libp2p.GSSendExt.ARM64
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

def atPayload (s : State) (q : Request) := GSSendExt.address (ptr s) q
def bytes (b : Word) (s : State) (q : Request) :=
  GSRpc.emit Memory.write8 (atPayload s q) (allocated b s q) payload

theorem payloadOwned (v : Valid q) (nz : place q ≠ 0) {i : Nat} (hi : i < 4) :
    stateBytes s q (atPayload s q+word i) := by
  have h := span v nz
  refine ⟨⟨(place q).toNat + i,by omega⟩,?_⟩
  simp [atPayload,GSSendExt.address,word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc]

theorem bytesStable (v : Valid q) (nz : place q ≠ 0) (b : Word) (s : State) :
    Stable (stateBytes s q) (allocated b s q) (bytes b s q) := by
  apply GSRpc.ARM64.emitStable _ (unchanged _ _)
  intro i hi
  rw [wire] at hi
  exact payloadOwned v nz hi

theorem peerAfter (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0) :
    peek (bytes b s q) ((arg s)+40) = word q.push.peer :=
  (kept (bytesStable e.valid nz b s) (fun x h st =>
    e.unaliased x (.inr st) (requestRange (j:=40) (by decide) h))).trans (z.peer e)

theorem fillEq (b : Word) (s : State) (q : Request) :
    filled b s q = poke (bytes b s q) ((arg s)+8) (word q.push.peer) := by
  simp only [filled,fill,poke,bytes,atPayload]

theorem fillStable (v : Valid q) (nz : place q ≠ 0) (b : Word) (s : State) :
    Stable (work s q) (allocated b s q) (filled b s q) := by
  have z := widen (bytesStable v nz b s) (Q:=work s q) (fun _ h => .inr (.inl h))
  rw [fillEq]
  exact changed z ((arg s)+8) (word q.push.peer) (fun _ h => .inr (.inr ((subrange 8 (by decide) h))))

theorem offeredStable (v : Valid q) (nz : place q ≠ 0) (z : Reserved b s q) :
    Stable (footprint s q) s.mem (offered b s q) := by
  have st := thenWrite z.full (widen (fillStable v nz b s) (workInside s q))
  exact st

theorem receipt (e : CallBoundary b s q) (z : Reserved b s q) (nz : place q ≠ 0) :
    peek (filled b s q) (arg s) = GSRpc.chunk (rpc q) := by
  rw [fillEq]
  refine (freshWord (m:=bytes b s q) (x:=(arg s)) (y:=(arg s)+8) (word q.push.peer) ?_).trans ?_
  · intro x hx
    apply apart (p:=(arg s)) (i:=0) (j:=8) (by decide) (by decide) (by decide)
    simpa [word,GSRpc.word,GSAlloc.word] using hx
  exact (kept (bytesStable e.valid nz b s) (fun x h st =>
    e.unaliased x (.inr st) (baseRange h))).trans z.chunkRead

theorem pushInput (e : CallBoundary b s q) (en : q.enabled ≠ 0) (nz : place q ≠ 0) (z : Reserved b s q) :
    GSPush.Inputs (peek (offered b s q)) (ptr s) (arg s) q.push := by
  apply pushInputs e.valid nz (e.metadata en nz)
  · exact receipt e z nz
  · unfold offered filled fill
    exact readWordWrite _ _ _

end Libp2p.GSSendExt.ARM64
