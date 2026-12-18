import Proofs.PeerIdProtoResult
import Proofs.PeerIdProtoX86_64Tail
import Requirements.PeerIdProtoX86_64Equal

namespace Libp2p.PeerIdProto.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64 platformState savedReg sha256_data_within)

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
variable {b : Val} {d : Relocation} {s u v t : Cpu}

set_option linter.unusedSimpArgs false in
theorem covered (b : Val) (d : Relocation) (s : Cpu) (i : Fin 26) :
    Covered (buffers b d s) (touches (buffers b d s) i.val) := by
  interval_cases i
  · intro a ha; cases ha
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
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inr (Or.inr ⟨rfl,0,by change 0+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inr (Or.inl ⟨rfl,rfl,by change 8 ≤ 512; decide⟩)
  · intro a ha; cases ha
  · intro a ha
    simp [touches] at ha
    subst a
    exact Or.inl ⟨8,by change 8+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩

end Libp2p.PeerIdProto.X86_64
