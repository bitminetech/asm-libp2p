import Proofs.PeerIdProtoResult
import Proofs.PeerIdProtoRISCV64Tail
import Requirements.PeerIdProtoRISCV64Equal

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

variable {b : Addr} {d : Relocation} {s t : CPU} {m n : Machine}


set_option maxRecDepth 16000
set_option maxHeartbeats 1250000
set_option linter.unusedSimpArgs false in
theorem covered (b : Addr) (d : Relocation) (s : CPU) (i : Fin 31) :
    ∀ x ∈ touches (buffers b d s) i.val, inBounds (buffers b d s) x := by
  interval_cases i
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨8,by change 8+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,16,by change 16+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,0,by change 0+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,24,by change 24+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,8,by change 8+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,32,by change 32+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,16,by change 16+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,40,by change 40+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,24,by change 24+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,48,by change 48+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,32,by change 32+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,56,by change 56+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,40,by change 40+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inl ⟨rfl,64,by change 64+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,48,by change 48+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,0,by change 0+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha; cases ha
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨8,by change 8+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha; cases ha
  · intro a ha; cases ha

end Libp2p.PeerIdProto.RISCV64
