import Models.RandomBelowRISCV64Trace

noncomputable section
namespace Libp2p.RandomBelow.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open LeanRV64D LeanRV64D.Functions
open VarintLength.RISCV64 (Encoding Site)
open MplexHeader.RISCV64 (jumpOffset jumpWord)

set_option maxRecDepth 50000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

def half (d : Relocation) (off : Nat) : BitVec 16 :=
  (image d)[off+1]!.toBitVec ++ (image d)[off]!.toBitVec

def whole (d : Relocation) (off : Nat) : BitVec 32 :=
  (image d)[off+3]!.toBitVec ++ (image d)[off+2]!.toBitVec ++ half d off

def raw (d : Relocation) (k : Site) : Prop :=
  k.offset % 2 = 0 ∧ k.offset + 2 ≤ 68 ∧
    match k.encoding with
    | .compressed w => isRVC (half d k.offset) = true ∧ half d k.offset = w
    | .base w => k.offset + 4 ≤ 68 ∧ isRVC (half d k.offset) = false ∧ whole d k.offset = w


theorem jalWord (d : Relocation) : whole d 8 = jumpWord d := by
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

theorem jalTag (d : Relocation) : isRVC (half d 8) = false := by
  have tag : (half d 8).setWidth 2 = 3#2 := by
    change (((jumpWord d >>> 8).setWidth 8 ++ (jumpWord d >>> 0).setWidth 8) : BitVec 16).setWidth 2 = _
    simp (config := {decide := true}) only [BitVec.setWidth_ushiftRight_eq_extractLsb,
      BitVec.setWidth_eq_extractLsb' (by decide : 2 ≤ 16),BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_extractLsb'_of_le, jumpWord]
    try rfl
  change (!((half d 8).setWidth 2 == 3#2)) = false
  rw [tag]; rfl

theorem bytesMatch (d : Relocation) (i : Nat) (hi : i < 24) : raw d (site d i) := by
  interval_cases i
  · have h : half d 0 = 29049#16 := by
      unfold half
      rw [show (image d)[0+1]!.toBitVec = 113#8 by rfl,
        show (image d)[0]!.toBitVec = 121#8 by rfl]
      rfl
    exact ⟨by change 0 % 2 = 0; decide,by change 0+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 2 = 62470#16 := by
      unfold half
      rw [show (image d)[2+1]!.toBitVec = 244#8 by rfl,
        show (image d)[2]!.toBitVec = 6#8 by rfl]
      rfl
    exact ⟨by change 2 % 2 = 0; decide,by change 2+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 4 = 61486#16 := by
      unfold half
      rw [show (image d)[4+1]!.toBitVec = 240#8 by rfl,
        show (image d)[4]!.toBitVec = 46#8 by rfl]
      rfl
    exact ⟨by change 4 % 2 = 0; decide,by change 4+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 6 = 34186#16 := by
      unfold half
      rw [show (image d)[6+1]!.toBitVec = 133#8 by rfl,
        show (image d)[6]!.toBitVec = 138#8 by rfl]
      rfl
    exact ⟨by change 6 % 2 = 0; decide,by change 6+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · exact ⟨by change 8 % 2 = 0; decide,by change 8+2 ≤ 68; decide,by change 8+4 ≤ 68; decide,jalTag d,jalWord d⟩
  · have h : half d 12 = 30082#16 := by
      unfold half
      rw [show (image d)[12+1]!.toBitVec = 117#8 by rfl,
        show (image d)[12]!.toBitVec = 130#8 by rfl]
      rfl
    exact ⟨by change 12 % 2 = 0; decide,by change 12+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 14 = 25218#16 := by
      unfold half
      rw [show (image d)[14+1]!.toBitVec = 98#8 by rfl,
        show (image d)[14]!.toBitVec = 130#8 by rfl]
      rfl
    exact ⟨by change 14 % 2 = 0; decide,by change 14+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 16 = 45827#16 := by
      unfold half
      rw [show (image d)[16+1]!.toBitVec = 179#8 by rfl,
        show (image d)[16]!.toBitVec = 3#8 by rfl]
      rfl
    have g : whole d 16 = 373507#32 := by
      unfold whole
      rw [show (image d)[16+3]!.toBitVec = 0#8 by rfl,
        show (image d)[16+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 16 % 2 = 0; decide,by change 16+2 ≤ 68; decide,by change 16+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 20 = 17281#16 := by
      unfold half
      rw [show (image d)[20+1]!.toBitVec = 67#8 by rfl,
        show (image d)[20]!.toBitVec = 129#8 by rfl]
      rfl
    exact ⟨by change 20 % 2 = 0; decide,by change 20+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 22 = 3603#16 := by
      unfold half
      rw [show (image d)[22+1]!.toBitVec = 14#8 by rfl,
        show (image d)[22]!.toBitVec = 19#8 by rfl]
      rfl
    have g : whole d 22 = 67112467#32 := by
      unfold whole
      rw [show (image d)[22+3]!.toBitVec = 4#8 by rfl,
        show (image d)[22+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 22 % 2 = 0; decide,by change 22+2 ≤ 68; decide,by change 22+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 26 = 56979#16 := by
      unfold half
      rw [show (image d)[26+1]!.toBitVec = 222#8 by rfl,
        show (image d)[26]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 26 = 66248339#32 := by
      unfold whole
      rw [show (image d)[26+3]!.toBitVec = 3#8 by rfl,
        show (image d)[26+2]!.toBitVec = 242#8 by rfl,h]
      rfl
    exact ⟨by change 26 % 2 = 0; decide,by change 26+2 ≤ 68; decide,by change 26+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 30 = 37526#16 := by
      unfold half
      rw [show (image d)[30+1]!.toBitVec = 146#8 by rfl,
        show (image d)[30]!.toBitVec = 150#8 by rfl]
      rfl
    exact ⟨by change 30 % 2 = 0; decide,by change 30+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 32 = 37790#16 := by
      unfold half
      rw [show (image d)[32+1]!.toBitVec = 147#8 by rfl,
        show (image d)[32]!.toBitVec = 158#8 by rfl]
      rfl
    exact ⟨by change 32 % 2 = 0; decide,by change 32+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 34 = 37878#16 := by
      unfold half
      rw [show (image d)[34+1]!.toBitVec = 147#8 by rfl,
        show (image d)[34]!.toBitVec = 246#8 by rfl]
      rfl
    exact ⟨by change 34 % 2 = 0; decide,by change 34+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 36 = 48819#16 := by
      unfold half
      rw [show (image d)[36+1]!.toBitVec = 190#8 by rfl,
        show (image d)[36]!.toBitVec = 179#8 by rfl]
      rfl
    have g : whole d 36 = 6536883#32 := by
      unfold whole
      rw [show (image d)[36+3]!.toBitVec = 0#8 by rfl,
        show (image d)[36+2]!.toBitVec = 99#8 by rfl,h]
      rfl
    exact ⟨by change 36 % 2 = 0; decide,by change 36+2 ≤ 68; decide,by change 36+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 40 = 7933#16 := by
      unfold half
      rw [show (image d)[40+1]!.toBitVec = 30#8 by rfl,
        show (image d)[40]!.toBitVec = 253#8 by rfl]
      rfl
    exact ⟨by change 40 % 2 = 0; decide,by change 40+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 42 = 65203#16 := by
      unfold half
      rw [show (image d)[42+1]!.toBitVec = 254#8 by rfl,
        show (image d)[42]!.toBitVec = 179#8 by rfl]
      rfl
    have g : whole d 42 = 7274163#32 := by
      unfold whole
      rw [show (image d)[42+3]!.toBitVec = 0#8 by rfl,
        show (image d)[42+2]!.toBitVec = 110#8 by rfl,h]
      rfl
    exact ⟨by change 42 % 2 = 0; decide,by change 42+2 ≤ 68; decide,by change 42+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 46 = 33715#16 := by
      unfold half
      rw [show (image d)[46+1]!.toBitVec = 131#8 by rfl,
        show (image d)[46]!.toBitVec = 179#8 by rfl]
      rfl
    have g : whole d 46 = 1104380851#32 := by
      unfold whole
      rw [show (image d)[46+3]!.toBitVec = 65#8 by rfl,
        show (image d)[46+2]!.toBitVec = 211#8 by rfl,h]
      rfl
    exact ⟨by change 46 % 2 = 0; decide,by change 46+2 ≤ 68; decide,by change 46+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 50 = 7805#16 := by
      unfold half
      rw [show (image d)[50+1]!.toBitVec = 30#8 by rfl,
        show (image d)[50]!.toBitVec = 125#8 by rfl]
      rfl
    exact ⟨by change 50 % 2 = 0; decide,by change 50+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 52 = 5091#16 := by
      unfold half
      rw [show (image d)[52+1]!.toBitVec = 19#8 by rfl,
        show (image d)[52]!.toBitVec = 227#8 by rfl]
      rfl
    have g : whole d 52 = 4262335459#32 := by
      unfold whole
      rw [show (image d)[52+3]!.toBitVec = 254#8 by rfl,
        show (image d)[52+2]!.toBitVec = 14#8 by rfl,h]
      rfl
    exact ⟨by change 52 % 2 = 0; decide,by change 52+2 ≤ 68; decide,by change 52+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 56 = 45091#16 := by
      unfold half
      rw [show (image d)[56+1]!.toBitVec = 176#8 by rfl,
        show (image d)[56]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 56 = 7712803#32 := by
      unfold whole
      rw [show (image d)[56+3]!.toBitVec = 0#8 by rfl,
        show (image d)[56+2]!.toBitVec = 117#8 by rfl,h]
      rfl
    exact ⟨by change 56 % 2 = 0; decide,by change 56+2 ≤ 68; decide,by change 56+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 60 = 28834#16 := by
      unfold half
      rw [show (image d)[60+1]!.toBitVec = 112#8 by rfl,
        show (image d)[60]!.toBitVec = 162#8 by rfl]
      rfl
    exact ⟨by change 60 % 2 = 0; decide,by change 60+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 62 = 24901#16 := by
      unfold half
      rw [show (image d)[62+1]!.toBitVec = 97#8 by rfl,
        show (image d)[62]!.toBitVec = 69#8 by rfl]
      rfl
    exact ⟨by change 62 % 2 = 0; decide,by change 62+2 ≤ 68; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 64 = 32871#16 := by
      unfold half
      rw [show (image d)[64+1]!.toBitVec = 128#8 by rfl,
        show (image d)[64]!.toBitVec = 103#8 by rfl]
      rfl
    have g : whole d 64 = 32871#32 := by
      unfold whole
      rw [show (image d)[64+3]!.toBitVec = 0#8 by rfl,
        show (image d)[64+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 64 % 2 = 0; decide,by change 64+2 ≤ 68; decide,by change 64+4 ≤ 68; decide,(congrArg isRVC h).trans rfl,g⟩

end Libp2p.RandomBelow.RISCV64
