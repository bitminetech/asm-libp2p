import Models.NsMixHashRISCV64Trace

noncomputable section
namespace Libp2p.NsMixHash.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

set_option maxRecDepth 50000
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false

def half (d : Relocation) (off : Nat) : BitVec 16 :=
  (image d)[off+1]!.toBitVec ++ (image d)[off]!.toBitVec

def whole (d : Relocation) (off : Nat) : BitVec 32 :=
  (image d)[off+3]!.toBitVec ++ (image d)[off+2]!.toBitVec ++ half d off

def raw (d : Relocation) (k : Site) : Prop :=
  k.offset % 2 = 0 ∧ k.offset + 2 ≤ 48 ∧
    match k.encoding with
    | .compressed w => isRVC (half d k.offset) = true ∧ half d k.offset = w
    | .base w => k.offset + 4 ≤ 48 ∧ isRVC (half d k.offset) = false ∧ whole d k.offset = w


theorem jalWord (d : Relocation) : whole d 36 = jumpWord d := by
  have bytes (w : BitVec 32) :
      @Eq (BitVec 32) ((w >>> 24).setWidth 8 ++ (w >>> 16).setWidth 8 ++
        ((w >>> 8).setWidth 8 ++ (w >>> 0).setWidth 8)) w := by
    simp only [BitVec.setWidth_ushiftRight_eq_extractLsb]
    have hi := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := w) (len₂ := 8) (by decide : 24 = 16 + 8)
    have lo := BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
      (x := w) (len₂ := 8) (by decide : 8 = 0 + 8)
    exact (congrArg₂ (fun a b : BitVec 16 => a ++ b) hi lo).trans
      ((BitVec.extractLsb'_append_extractLsb'_eq_extractLsb'
        (x := w) (len₂ := 16) (by decide : 16 = 0 + 16)).trans BitVec.extractLsb'_eq_self)
  exact bytes (jumpWord d)

theorem jalTag (d : Relocation) : isRVC (half d 36) = false := by
  have tag : (half d 36).setWidth 2 = 3#2 := by
    change (((jumpWord d >>> 8).setWidth 8 ++ (jumpWord d >>> 0).setWidth 8) : BitVec 16).setWidth 2 = _
    simp (config := {decide := true}) only [BitVec.setWidth_ushiftRight_eq_extractLsb,
      BitVec.setWidth_eq_extractLsb' (by decide : 2 ≤ 16),BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_extractLsb'_of_le, jumpWord]
    try rfl
  change (!((half d 36).setWidth 2 == 3#2)) = false
  rw [tag]; rfl

theorem bytesMatch (d : Relocation) (i : Nat) (hi : i < 14) : raw d (site d i) := by
  interval_cases i
  · have h : half d 0 = 4417#16 := by
      unfold half
      rw [show (image d)[0+1]!.toBitVec = 17#8 by rfl,
        show (image d)[0]!.toBitVec = 65#8 by rfl]
      rfl
    exact ⟨by change 0 % 2 = 0; decide,by change 0+2 ≤ 48; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 2 = 58374#16 := by
      unfold half
      rw [show (image d)[2+1]!.toBitVec = 228#8 by rfl,
        show (image d)[2]!.toBitVec = 6#8 by rfl]
      rfl
    exact ⟨by change 2 % 2 = 0; decide,by change 2+2 ≤ 48; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 4 = 45699#16 := by
      unfold half
      rw [show (image d)[4+1]!.toBitVec = 178#8 by rfl,
        show (image d)[4]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 4 = 373379#32 := by
      unfold whole
      rw [show (image d)[4+3]!.toBitVec = 0#8 by rfl,
        show (image d)[4+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 4 % 2 = 0; decide,by change 4+2 ≤ 48; decide,by change 4+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 8 = 15395#16 := by
      unfold half
      rw [show (image d)[8+1]!.toBitVec = 60#8 by rfl,
        show (image d)[8]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 8 = 5585955#32 := by
      unfold whole
      rw [show (image d)[8+3]!.toBitVec = 0#8 by rfl,
        show (image d)[8+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 8 % 2 = 0; decide,by change 8+2 ≤ 48; decide,by change 8+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 12 = 45699#16 := by
      unfold half
      rw [show (image d)[12+1]!.toBitVec = 178#8 by rfl,
        show (image d)[12]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 12 = 8761987#32 := by
      unfold whole
      rw [show (image d)[12+3]!.toBitVec = 0#8 by rfl,
        show (image d)[12+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 12 % 2 = 0; decide,by change 12+2 ≤ 48; decide,by change 12+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 16 = 12323#16 := by
      unfold half
      rw [show (image d)[16+1]!.toBitVec = 48#8 by rfl,
        show (image d)[16]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 16 = 39137315#32 := by
      unfold whole
      rw [show (image d)[16+3]!.toBitVec = 2#8 by rfl,
        show (image d)[16+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 16 % 2 = 0; decide,by change 16+2 ≤ 48; decide,by change 16+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 20 = 45699#16 := by
      unfold half
      rw [show (image d)[20+1]!.toBitVec = 178#8 by rfl,
        show (image d)[20]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 20 = 17150595#32 := by
      unfold whole
      rw [show (image d)[20+3]!.toBitVec = 1#8 by rfl,
        show (image d)[20+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 20 % 2 = 0; decide,by change 20+2 ≤ 48; decide,by change 20+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 24 = 13347#16 := by
      unfold half
      rw [show (image d)[24+1]!.toBitVec = 52#8 by rfl,
        show (image d)[24]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 24 = 39138339#32 := by
      unfold whole
      rw [show (image d)[24+3]!.toBitVec = 2#8 by rfl,
        show (image d)[24+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 24 % 2 = 0; decide,by change 24+2 ≤ 48; decide,by change 24+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 28 = 45699#16 := by
      unfold half
      rw [show (image d)[28+1]!.toBitVec = 178#8 by rfl,
        show (image d)[28]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 28 = 25539203#32 := by
      unfold whole
      rw [show (image d)[28+3]!.toBitVec = 1#8 by rfl,
        show (image d)[28+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 28 % 2 = 0; decide,by change 28+2 ≤ 48; decide,by change 28+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 32 = 14371#16 := by
      unfold half
      rw [show (image d)[32+1]!.toBitVec = 56#8 by rfl,
        show (image d)[32]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 32 = 39139363#32 := by
      unfold whole
      rw [show (image d)[32+3]!.toBitVec = 2#8 by rfl,
        show (image d)[32+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 32 % 2 = 0; decide,by change 32+2 ≤ 48; decide,by change 32+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · exact ⟨by change 36 % 2 = 0; decide,by change 36+2 ≤ 48; decide,by change 36+4 ≤ 48; decide,jalTag d,jalWord d⟩
  · have h : half d 40 = 24738#16 := by
      unfold half
      rw [show (image d)[40+1]!.toBitVec = 96#8 by rfl,
        show (image d)[40]!.toBitVec = 162#8 by rfl]
      rfl
    exact ⟨by change 40 % 2 = 0; decide,by change 40+2 ≤ 48; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 42 = 321#16 := by
      unfold half
      rw [show (image d)[42+1]!.toBitVec = 1#8 by rfl,
        show (image d)[42]!.toBitVec = 65#8 by rfl]
      rfl
    exact ⟨by change 42 % 2 = 0; decide,by change 42+2 ≤ 48; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 44 = 32871#16 := by
      unfold half
      rw [show (image d)[44+1]!.toBitVec = 128#8 by rfl,
        show (image d)[44]!.toBitVec = 103#8 by rfl]
      rfl
    have g : whole d 44 = 32871#32 := by
      unfold whole
      rw [show (image d)[44+3]!.toBitVec = 0#8 by rfl,
        show (image d)[44+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 44 % 2 = 0; decide,by change 44+2 ≤ 48; decide,by change 44+4 ≤ 48; decide,
      (congrArg isRVC h).trans rfl,g⟩

end Libp2p.NsMixHash.RISCV64
