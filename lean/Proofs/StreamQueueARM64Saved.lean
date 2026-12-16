import Proofs.StreamQueueARM64Alloc
namespace Libp2p.StreamQueue.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open PeerEvict.ARM64 (Stable spAlignedOf readWordWrite)
open VarintLength.ARM64 (ambient write8_perm write8_allPerm)
open SeenFind (subrange)
set_option maxRecDepth 50000
set_option maxHeartbeats 12000000
set_option linter.unusedSimpArgs false

variable {b : Word} {s t u : State} {q : Request} {m n : Memory}



theorem stackKeep (e : CallBoundary b s q) {i : Nat} (hi : i+8 ≤ 48) :
    (postAlloc b s q).read64 (frame s + word i) =
      (spill s (saved s)).read64 (frame s + word i) := by
  apply keep (allocated e.valid b s |>.1)
  intro j hj hit
  have inside : localBytes s (frame s+word i+word j) :=
    ⟨⟨i + j,by omega⟩,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  exact (e.stackApart _ inside) (.inl hit)

theorem stackWords (e : CallBoundary b s q) :
    (postAlloc b s q).read64 (frame s+16) = ptr s ∧
    (postAlloc b s q).read64 (frame s+24) = arg s ∧
    (postAlloc b s q).read64 (frame s+32) = src s := by
  refine ⟨(stackKeep e (i:=16) (by decide)).trans ?_,(stackKeep e (i:=24) (by decide)).trans ?_,
    (stackKeep e (i:=32) (by decide)).trans (readWordWrite _ _ _)⟩
  · rw [spill,pair]
    exact (readApart _ _ 16 32 (by decide) (by decide) _).trans
      ((readApart _ _ 16 24 (by decide) (by decide) _).trans (readWordWrite _ _ _))
  · rw [spill,pair]
    exact (readApart _ _ 24 32 (by decide) (by decide) _).trans (readWordWrite _ _ _)

theorem stackFinish (e : CallBoundary b s q)
    (law : Stable (Writes (ptr s) (arg s) q) (spill s (saved s)) n) :
    n.read64 (frame s) = s.readReg64 .x29 ∧ n.read64 (frame s+8) = s.readReg64 .lr := by
  have orig (i : Nat) (hi : i ≤ 8) :
      n.read64 (frame s+word i) = (saved s).read64 (frame s+word i) := by
    refine (keep law ?_).trans ?_
    · intro j hj
      exact e.stackApart _ ⟨⟨i + j,by omega⟩,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
    · unfold spill pair
      exact (readApart _ _ i 32 (by omega) (by decide) _).trans
        ((readApart _ _ i 24 (by omega) (by decide) _).trans
          (readApart _ _ i 16 (by omega) (by decide) _))
  have zero := orig 0 (by decide)
  simp [word] at zero
  exact ⟨zero.trans (restore s).1,(orig 8 (by decide)).trans (restore s).2⟩

end Libp2p.StreamQueue.ARM64
