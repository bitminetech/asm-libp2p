import Proofs.GSSendGraftARM64Bytes
namespace Libp2p.GSSendGraft.ARM64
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

open GSRpc (Encoding emit writes)
theorem outerEmit (e : CallBoundary b s q) {p w : Word} {xs : List Byte} {m : Memory} (enc : Encoding w xs)
    (h : Writing s t (b+120) p w m) (st : Stable (footprint s q) s.mem m)
    (can : ∀ i < xs.length, Writable s q (p+word i)) :
    ∃ u y, Segment b t (writes (outerMore b) (outerLast b) p xs.length) u ∧
      Writing s u (b+156) (p+word xs.length) y (emit Memory.write8 p m xs) := by
  induction enc generalizing t p m with
  | last w small =>
    have first : Writable s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := outerLastRun e h st first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : Writable s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := outerMoreRun e h st first large
    have rest : ∀ i < tail.length, Writable s q (p+1+word i) := by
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

theorem innerEmit (e : CallBoundary b s q) {p w : Word} {xs : List Byte} {m : Memory} (enc : Encoding w xs)
    (h : Writing s t (b+180) p w m) (st : Stable (footprint s q) s.mem m)
    (can : ∀ i < xs.length, Writable s q (p+word i)) :
    ∃ u y, Segment b t (writes (innerMore b) (innerLast b) p xs.length) u ∧
      Writing s u (b+216) (p+word xs.length) y (emit Memory.write8 p m xs) := by
  induction enc generalizing t p m with
  | last w small =>
    have first : Writable s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,done⟩ := innerLastRun e h st first small
    exact ⟨u,w,path,done⟩
  | more w large enc ih =>
    rename_i tail
    have first : Writable s q p := by simpa [word,GSRpc.word,GSAlloc.word] using can 0 (by simp)
    obtain ⟨u,path,next⟩ := innerMoreRun e h st first large
    have rest : ∀ i < tail.length, Writable s q (p+1+word i) := by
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

end Libp2p.GSSendGraft.ARM64
