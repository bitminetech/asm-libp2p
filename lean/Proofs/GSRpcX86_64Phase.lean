import Proofs.GSRpcX86_64Key
namespace Libp2p.GSRpc.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




def encoded (b : Word) (s : Cpu) (q : Request) := encode Mem.write s.regs.rdi q (allocated b s q)

theorem encodedOk (e : Boundary r b s q) :
    Stable (stateBytes s q) (allocated b s q) (encoded b s q) := by
  unfold encoded encode
  split
  · exact unchanged _ _
  · rename_i nz
    exact emitStable _ (unchanged _ _) (fun i hi => payloadOwned e.valid nz hi)

theorem completeOk (e : Boundary r b s q) :
    Stable (owned s q) s.mem (encoded b s q) :=
  thenWrite (allocatedOk e) (widen (encodedOk e) fun _ h => .inr (.inl h))

theorem doneEq (b : Word) (s : Cpu) (q : Request) :
    poke (encoded b s q) (s.regs.rsi+8) (place q) = result b s q := by
  simp only [result,reference,poke,encoded,allocated,saved,id]

theorem finalOk (e : Boundary r b s q) : Stable (owned s q) s.mem (result b s q) := by
  rw [←doneEq]
  exact changed (completeOk e) (s.regs.rsi+8) (place q) (fun _ h => .inr (.inr (requestRange (j:=8) (by decide) h)))

private theorem finishOffset (p x a d : Word) :
    p+(x+24)+a+1+d-p = x+24+(a+(1+d)) := by
  simp only [BitVec.add_assoc]
  rw [BitVec.add_comm p,BitVec.add_sub_cancel]

theorem writeRun (e : Boundary r b s q) (nz : chunk q ≠ 0)
    (h : Ready s t (b+79) (chunk q) (allocated b s q)) :
    ∃ u, Segment r b t (writePhase b s q) u ∧
      Ready s u (b+191) (place q) (encoded b s q) := by
  have length := congrArg List.length (headerEq e.valid)
  rw [List.length_append,List.length_cons] at length
  have bounds : ∀ a c n : Nat, n = a+(c+1) → (∀ i < a, i < n) ∧ a < n ∧ (∀ i < c, a + (1 + i) < n) := by
    intro a c n he
    exact ⟨fun _ _ => by omega,by omega,fun _ _ => by omega⟩
  obtain ⟨o,k,l⟩ := bounds _ _ _ length
  have whole := inHeader e nz
  have outer : ∀ i < (code (body q)).length, Writable r s q (origin s q+word i) :=
    fun i hi => whole i (o i hi)
  have key : Writable r s q (keyAt s q) := whole (code (body q)).length k
  have inner : ∀ i < (code q.length).length, Writable r s q (keyAt s q+1+word i) := by
    intro i hi
    simpa [keyAt,word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using
      whole ((code (body q)).length + (1 + i)) (l i hi)
  obtain ⟨_,p0,h0⟩ := prepareWriteRun e h
  obtain ⟨_,_,p1,h1⟩ := outerEmit e (encoding (body q)) h0 (allocatedOk e) outer
  have st1 := emitStable (x:=origin s q) (code (body q)) (unchanged (allocated b s q) (stateBytes s q))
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
  have atEnd : keyAt s q+1+word (code q.length).length-s.regs.rdi = place q := by
    rw [place,if_neg nz,length,Nat.add_comm (code q.length).length 1]
    simp only [keyAt,origin,start,word,GSAlloc.word,BitVec.ofNat_add]
    exact finishOffset s.regs.rdi (chunk q) (word (code (body q)).length) (word (code q.length).length)
  unfold keyAt at atEnd
  rw [atEnd] at h4
  rw [encoded,encode,if_neg nz,headerEq e.valid,emit_append]
  exact h4

theorem choose (e : Boundary r b s q) (h : Returned b s t q) :
    ∃ u, Segment r b t (checkChunk b s ++ if chunk q = 0 then [] else writePhase b s q) u ∧
      Ready s u (b+191) (place q) (encoded b s q) := by
  obtain ⟨u,p,h0⟩ := checkChunkRun e h
  by_cases nz : chunk q = 0
  · rw [if_pos nz,List.append_nil]
    rw [if_pos nz,nz] at h0
    rw [place,if_pos nz,encoded,encode,if_pos nz]
    exact ⟨u,p,h0⟩
  rw [if_neg nz] at h0 ⊢
  obtain ⟨v,g,hg⟩ := writeRun e nz h0
  exact ⟨v,p.append g,hg⟩

end Libp2p.GSRpc.X86_64
