import Requirements.RandomBelowARM64Equal
import Proofs.RandomBelowARM64Tail
import Proofs.RandomBelowFrame

namespace Libp2p.RandomBelow.ARM64
open Arm64 Crypto.ARM64.Imported

variable {b : Word} {d r : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false in
theorem covered (b : Word) (d r : Relocation) (s : State) (i : Fin 23) :
    Covered (buffers b d r s) (touches (buffers b d r s) i.val) := by
  interval_cases i
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl ⟨48,by change 48+8 ≤ 64;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
    · exact Or.inl ⟨56,by change 56+8 ≤ 64;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨32,by change 32+8 ≤ 64;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨32,by change 32+8 ≤ 64;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨0,by change 0+8 ≤ 64;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · intro a ha; cases ha
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl ⟨48,by change 48+8 ≤ 64;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
    · exact Or.inl ⟨56,by change 56+8 ≤ 64;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha; cases ha

end Libp2p.RandomBelow.ARM64
