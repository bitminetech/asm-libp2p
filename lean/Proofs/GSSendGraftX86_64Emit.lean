import Proofs.GSSendGraftX86_64Bytes
namespace Libp2p.GSSendGraft.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}




open GSRpc (Encoding emit writes)
theorem outerEmit (e : Boundary r b s q) {p w : Word} {xs : List Byte} {m : Mem} (enc : Encoding w xs)
    (h : Writing s t (b+122) p w m) (st : Stable (footprint s q) s.mem m)
    (can : ∀ i < xs.length, Writable r s q (p+word i)) :
    ∃ u y, Segment r b t (writes (outerMore b) (outerLast b) p xs.length) u ∧
      Writing s u (b+158) (p+word xs.length) y (emit Mem.write p m xs) := by
  induction enc generalizing t p m with
  | last w small =>
    have first : Writable r s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := outerLastRun e h st first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : Writable r s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := outerMoreRun e h st first large
    have rest : ∀ i < tail.length, Writable r s q (p+1+word i) := by
      intro i hi
      simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using can (1 + i) (by simp; omega)
    obtain ⟨v,y,finish,done⟩ := ih next (byteStable st (.inl (.inr (.inl first.1))) _) rest
    refine ⟨v,y,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append finish
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact done

theorem innerEmit (e : Boundary r b s q) {p w : Word} {xs : List Byte} {m : Mem} (enc : Encoding w xs)
    (h : Writing s t (b+176) p w m) (st : Stable (footprint s q) s.mem m)
    (can : ∀ i < xs.length, Writable r s q (p+word i)) :
    ∃ u y, Segment r b t (writes (innerMore b) (innerLast b) p xs.length) u ∧
      Writing s u (b+212) (p+word xs.length) y (emit Mem.write p m xs) := by
  induction enc generalizing t p m with
  | last w small =>
    have first : Writable r s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := innerLastRun e h st first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : Writable r s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := innerMoreRun e h st first large
    have rest : ∀ i < tail.length, Writable r s q (p+1+word i) := by
      intro i hi
      simpa [word,GSRpc.word,GSAlloc.word,BitVec.ofNat_add,BitVec.add_assoc] using can (1 + i) (by simp; omega)
    obtain ⟨v,y,finish,done⟩ := ih next (byteStable st (.inl (.inr (.inl first.1))) _) rest
    refine ⟨v,y,?_,?_⟩
    · have ne := enc.ne
      cases tail with
      | nil => contradiction
      | cons => exact path.append finish
    · rw [List.length_cons,Nat.add_comm tail.length,show word (1 + tail.length) =
        1 + word tail.length from BitVec.ofNat_add ..,← BitVec.add_assoc]
      exact done

end Libp2p.GSSendGraft.X86_64
