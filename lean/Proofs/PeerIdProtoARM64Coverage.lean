import Proofs.PeerIdProtoResult
import Proofs.PeerIdProtoARM64Strict
import Proofs.PeerIdProtoARM64Tail
import Requirements.PeerIdProtoARM64Equal

namespace Libp2p.PeerIdProto.ARM64
open Arm64
open Crypto.ARM64.Imported
variable {b : Word} {d : Relocation} {s t : State}
set_option maxRecDepth 30000
set_option maxHeartbeats 1200000



set_option linter.unusedSimpArgs false in
theorem covered (b : Word) (d : Relocation) (s : State) (i : Fin 21) :
    Covered (buffers b d s) (touches (buffers b d s) i.val) := by
  interval_cases i
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl ⟨0,by change 0+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩
    · exact Or.inl ⟨8,by change 8+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩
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
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,24,by change 24+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,32,by change 32+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,8,by change 8+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,16,by change 16+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,40,by change 40+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,48,by change 48+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,24,by change 24+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,32,by change 32+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,56,by change 56+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨rfl,64,by change 64+8 ≤ 152; decide,by simp [word,BitVec.add_assoc]⟩))
  · intro a ha
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,40,by change 40+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl,48,by change 48+8 ≤ 56; decide,by simp [word,BitVec.add_assoc]⟩))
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
    simp only [touches,pair,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl
    · exact Or.inl ⟨0,by change 0+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩
    · exact Or.inl ⟨8,by change 8+8 ≤ 16; decide,by simp [word,BitVec.add_assoc]⟩
  · intro a ha; cases ha

end Libp2p.PeerIdProto.ARM64
