import Requirements.RandomBelowX86_64Equal
import Proofs.RandomBelowX86_64Tail
import Proofs.RandomBelowFrame

namespace Libp2p.RandomBelow.X86_64
open X86 Crypto.X86_64

variable {b : Word} {d r : Relocation} {s t : Cpu}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000

set_option linter.unusedSimpArgs false in
theorem covered (b : Word) (d r : Relocation) (s : Cpu) (i : Fin 22) :
    Covered (buffers b d r s) (touches (buffers b d r s) i.val) := by
  interval_cases i
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨32,by change 32+8 ≤ 48;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr ⟨rfl,(BitVec.sub_add_cancel _ _).symm,rfl,(by decide : 80 ≤ 80)⟩)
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
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨40,by change 40+8 ≤ 48;decide,by simp [word,RandomBlock.word,BitVec.add_assoc]⟩

end Libp2p.RandomBelow.X86_64
