import Requirements.RandomBelowRISCV64Equal
import Proofs.RandomBelowRISCV64Tail
import Proofs.RandomBelowFrame

noncomputable section
namespace Libp2p.RandomBelow.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

variable {b : Word} {d r : Relocation} {s t : CPU} {m a : Machine}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false in
theorem covered (b : Word) (d r : Relocation) (s : CPU) (i : Fin 24) :
    ∀ x ∈ touches (buffers b d r s) i.val, inBounds (buffers b d r s) x := by
  interval_cases i
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨40,by change 40+8 ≤ 48;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨32,by change 32+8 ≤ 48;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨32,by change 32+8 ≤ 48;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨0,by change 0+8 ≤ 48;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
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
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨40,by change 40+8 ≤ 48;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha; cases ha
  · intro a ha; cases ha

end Libp2p.RandomBelow.RISCV64
