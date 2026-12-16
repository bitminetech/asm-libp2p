import Proofs.GSRpcARM64Key
namespace Libp2p.GSRpc.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 18000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}

open SeenFind (AtByte)

def encoded (s : State) (q : Request) := encode Memory.write8 (ptr s) q (allocated s q)

theorem encodedOk (e : CallBoundary b s q) :
    Stable (stateBytes s q) (allocated s q) (encoded s q) := by
  unfold encoded encode
  split
  · exact unchanged _ _
  · rename_i nz
    exact emitStable _ (unchanged _ _) (fun i hi => payloadOwned e.valid nz hi)

theorem completeOk (e : CallBoundary b s q) :
    Stable (owned s q) s.mem (encoded s q) :=
  thenWrite (allocatedOk e) (widen (encodedOk e) fun _ h => .inr (.inl h))

theorem doneEq (s : State) (q : Request) :
    poke (encoded s q) ((arg s)+8) (place q) = result s q := by
  simp only [result,reference,poke,encoded,allocated,saved,id]

theorem finalOk (e : CallBoundary b s q) : Stable (owned s q) s.mem (result s q) := by
  rw [←doneEq]
  exact changed (completeOk e) ((arg s)+8) (place q) (fun _ h => .inr (.inr (requestRange (j:=8) (by decide) h)))

private theorem finishOffset (p x a d : Word) :
    p+(x+24)+a+1+d-p = x+24+(a+(1+d)) := by
  simp only [BitVec.add_assoc]
  rw [BitVec.add_comm p,BitVec.add_sub_cancel]

theorem writeRun (e : CallBoundary b s q) (nz : chunk q ≠ 0)
    (h : Ready s t (b+76) (chunk q) (allocated s q)) :
    ∃ u, Segment b t (writePhase b s q) u ∧
      Ready s u (b+192) (place q) (encoded s q) := by
  have length := congrArg List.length (headerEq e.valid)
  rw [List.length_append,List.length_cons] at length
  have bounds : ∀ a c n : Nat, n = a+(c+1) → (∀ i < a, i < n) ∧ a < n ∧ (∀ i < c, a + (1 + i) < n) := by
    intro a c n he
    exact ⟨fun _ _ => by omega,by omega,fun _ _ => by omega⟩
  obtain ⟨o,k,l⟩ := bounds _ _ _ length
  have whole := inHeader e nz
  have outer : ∀ i < (code (body q)).length, Writable s q (origin s q+word i) :=
    fun i hi => whole i (o i hi)
  have key : Writable s q (keyAt s q) := whole (code (body q)).length k
  have inner : ∀ i < (code q.length).length, Writable s q (keyAt s q+1+word i) := by
    intro i hi
    simpa [keyAt,word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using
      whole ((code (body q)).length + (1 + i)) (l i hi)
  obtain ⟨_,p0,h0⟩ := prepareWriteRun e h
  obtain ⟨_,_,p1,h1⟩ := outerEmit e (encoding (body q)) h0 (allocatedOk e) outer
  have st1 := emitStable (x:=origin s q) (code (body q)) (unchanged (allocated s q) (stateBytes s q))
    (fun i hi => (outer i hi).1)
  have global := thenWrite (allocatedOk e) (widen st1 fun _ h => .inr (.inl h))
  obtain ⟨_,p2,h2⟩ := writeKeyRun e h1 global st1 key
  obtain ⟨_,_,p3,h3⟩ := innerEmit e (encoding q.length) h2
    (byteStable global (.inr (.inl key.1)) _) inner
  have stable := emitStable (x:=keyAt s q+1) (code q.length)
    (byteStable global (a:=keyAt s q) (.inr (.inl key.1)) ((tag q).truncate 8))
    (fun i hi => .inr (.inl (inner i hi).1))
  obtain ⟨u,p4,h4⟩ := finishBytesRun e h3 stable
  refine ⟨u,(((p0.append p1).append p2).append p3).append p4,?_⟩
  have atEnd : keyAt s q+1+word (code q.length).length-(ptr s) = place q := by
    rw [place,if_neg nz,length,Nat.add_comm (code q.length).length 1]
    simp only [keyAt,origin,start,word,GSAlloc.word,BitVec.ofNat_add]
    exact finishOffset (ptr s) (chunk q) (word (code (body q)).length) (word (code q.length).length)
  unfold keyAt at atEnd
  rw [atEnd] at h4
  rw [encoded,encode,if_neg nz,headerEq e.valid,emit_append]
  exact h4

theorem choose (e : CallBoundary b s q) (h : Returned b s t q) :
    ∃ u, Segment b t (checkChunk b s ++ if chunk q = 0 then [] else writePhase b s q) u ∧
      Ready s u (b+192) (place q) (encoded s q) := by
  obtain ⟨u,p,h0⟩ := checkChunkRun e h
  by_cases nz : chunk q = 0
  · rw [if_pos nz,List.append_nil]
    rw [if_pos nz,nz] at h0
    rw [place,if_pos nz,encoded,encode,if_pos nz]
    exact ⟨u,p,h0⟩
  rw [if_neg nz] at h0 ⊢
  obtain ⟨v,g,hg⟩ := writeRun e nz h0
  exact ⟨v,p.append g,hg⟩

end Libp2p.GSRpc.ARM64
