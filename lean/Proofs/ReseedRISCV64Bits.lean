import Models.ReseedRISCV64Trace

noncomputable section
namespace Libp2p.Reseed.RISCV64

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
  k.offset % 2 = 0 ∧ k.offset + 2 ≤ 80 ∧
    match k.encoding with
    | .compressed w => isRVC (half d k.offset) = true ∧ half d k.offset = w
    | .base w => k.offset + 4 ≤ 80 ∧ isRVC (half d k.offset) = false ∧ whole d k.offset = w


theorem jalWord (d : Relocation) : whole d 70 = jumpWord d := by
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

theorem jalTag (d : Relocation) : isRVC (half d 70) = false := by
  have tag : (half d 70).setWidth 2 = 3#2 := by
    change (((jumpWord d >>> 8).setWidth 8 ++ (jumpWord d >>> 0).setWidth 8) : BitVec 16).setWidth 2 = _
    simp (config := {decide := true}) only [BitVec.setWidth_ushiftRight_eq_extractLsb,
      BitVec.setWidth_eq_extractLsb' (by decide : 2 ≤ 16),BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_extractLsb'_of_le, jumpWord]
    try rfl
  change (!((half d 70).setWidth 2 == 3#2)) = false
  rw [tag]; rfl

theorem bytesMatch (d : Relocation) (i : Nat) (hi : i < 29) : raw d (site d i) := by
  interval_cases i
  · have h : half d 0 = 28957#16 := by
      unfold half
      rw [show (image d)[0+1]!.toBitVec = 113#8 by rfl,
        show (image d)[0]!.toBitVec = 29#8 by rfl]
      rfl
    exact ⟨by change 0 % 2 = 0; decide,by change 0+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 2 = 60550#16 := by
      unfold half
      rw [show (image d)[2+1]!.toBitVec = 236#8 by rfl,
        show (image d)[2]!.toBitVec = 134#8 by rfl]
      rfl
    exact ⟨by change 2 % 2 = 0; decide,by change 2+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 4 = 659#16 := by
      unfold half
      rw [show (image d)[4+1]!.toBitVec = 2#8 by rfl,
        show (image d)[4]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 4 = 92275347#32 := by
      unfold whole
      rw [show (image d)[4+3]!.toBitVec = 5#8 by rfl,
        show (image d)[4+2]!.toBitVec = 128#8 by rfl,h]
      rfl
    exact ⟨by change 4 % 2 = 0; decide,by change 4+2 ≤ 80; decide,by change 4+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 8 = 57366#16 := by
      unfold half
      rw [show (image d)[8+1]!.toBitVec = 224#8 by rfl,
        show (image d)[8]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 8 % 2 = 0; decide,by change 8+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 10 = 17121#16 := by
      unfold half
      rw [show (image d)[10+1]!.toBitVec = 66#8 by rfl,
        show (image d)[10]!.toBitVec = 225#8 by rfl]
      rfl
    exact ⟨by change 10 % 2 = 0; decide,by change 10+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 12 = 58390#16 := by
      unfold half
      rw [show (image d)[12+1]!.toBitVec = 228#8 by rfl,
        show (image d)[12]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 12 % 2 = 0; decide,by change 12+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 14 = 659#16 := by
      unfold half
      rw [show (image d)[14+1]!.toBitVec = 2#8 by rfl,
        show (image d)[14]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 14 = 67109523#32 := by
      unfold whole
      rw [show (image d)[14+3]!.toBitVec = 4#8 by rfl,
        show (image d)[14+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 14 % 2 = 0; decide,by change 14+2 ≤ 80; decide,by change 14+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 18 = 59414#16 := by
      unfold half
      rw [show (image d)[18+1]!.toBitVec = 232#8 by rfl,
        show (image d)[18]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 18 % 2 = 0; decide,by change 18+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 20 = 45699#16 := by
      unfold half
      rw [show (image d)[20+1]!.toBitVec = 178#8 by rfl,
        show (image d)[20]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 20 = 373379#32 := by
      unfold whole
      rw [show (image d)[20+3]!.toBitVec = 0#8 by rfl,
        show (image d)[20+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 20 % 2 = 0; decide,by change 20+2 ≤ 80; decide,by change 20+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 24 = 60438#16 := by
      unfold half
      rw [show (image d)[24+1]!.toBitVec = 236#8 by rfl,
        show (image d)[24]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 24 % 2 = 0; decide,by change 24+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 26 = 45699#16 := by
      unfold half
      rw [show (image d)[26+1]!.toBitVec = 178#8 by rfl,
        show (image d)[26]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 26 = 8761987#32 := by
      unfold whole
      rw [show (image d)[26+3]!.toBitVec = 0#8 by rfl,
        show (image d)[26+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 26 % 2 = 0; decide,by change 26+2 ≤ 80; decide,by change 26+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 30 = 61462#16 := by
      unfold half
      rw [show (image d)[30+1]!.toBitVec = 240#8 by rfl,
        show (image d)[30]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 30 % 2 = 0; decide,by change 30+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 32 = 45699#16 := by
      unfold half
      rw [show (image d)[32+1]!.toBitVec = 178#8 by rfl,
        show (image d)[32]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 32 = 17150595#32 := by
      unfold whole
      rw [show (image d)[32+3]!.toBitVec = 1#8 by rfl,
        show (image d)[32+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 32 % 2 = 0; decide,by change 32+2 ≤ 80; decide,by change 32+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 36 = 62486#16 := by
      unfold half
      rw [show (image d)[36+1]!.toBitVec = 244#8 by rfl,
        show (image d)[36]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 36 % 2 = 0; decide,by change 36+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 38 = 45699#16 := by
      unfold half
      rw [show (image d)[38+1]!.toBitVec = 178#8 by rfl,
        show (image d)[38]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 38 = 25539203#32 := by
      unfold whole
      rw [show (image d)[38+3]!.toBitVec = 1#8 by rfl,
        show (image d)[38+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 38 % 2 = 0; decide,by change 38+2 ≤ 80; decide,by change 38+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 42 = 63510#16 := by
      unfold half
      rw [show (image d)[42+1]!.toBitVec = 248#8 by rfl,
        show (image d)[42]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 42 % 2 = 0; decide,by change 42+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 44 = 12931#16 := by
      unfold half
      rw [show (image d)[44+1]!.toBitVec = 50#8 by rfl,
        show (image d)[44]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 44 = 340611#32 := by
      unfold whole
      rw [show (image d)[44+3]!.toBitVec = 0#8 by rfl,
        show (image d)[44+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 44 % 2 = 0; decide,by change 44+2 ≤ 80; decide,by change 44+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 48 = 64534#16 := by
      unfold half
      rw [show (image d)[48+1]!.toBitVec = 252#8 by rfl,
        show (image d)[48]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 48 % 2 = 0; decide,by change 48+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 50 = 12931#16 := by
      unfold half
      rw [show (image d)[50+1]!.toBitVec = 50#8 by rfl,
        show (image d)[50]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 50 = 8729219#32 := by
      unfold whole
      rw [show (image d)[50+3]!.toBitVec = 0#8 by rfl,
        show (image d)[50+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 50 % 2 = 0; decide,by change 50+2 ≤ 80; decide,by change 50+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 54 = 57494#16 := by
      unfold half
      rw [show (image d)[54+1]!.toBitVec = 224#8 by rfl,
        show (image d)[54]!.toBitVec = 150#8 by rfl]
      rfl
    exact ⟨by change 54 % 2 = 0; decide,by change 54+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 56 = 12931#16 := by
      unfold half
      rw [show (image d)[56+1]!.toBitVec = 50#8 by rfl,
        show (image d)[56]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 56 = 17117827#32 := by
      unfold whole
      rw [show (image d)[56+3]!.toBitVec = 1#8 by rfl,
        show (image d)[56+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 56 % 2 = 0; decide,by change 56+2 ≤ 80; decide,by change 56+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 60 = 58518#16 := by
      unfold half
      rw [show (image d)[60+1]!.toBitVec = 228#8 by rfl,
        show (image d)[60]!.toBitVec = 150#8 by rfl]
      rfl
    exact ⟨by change 60 % 2 = 0; decide,by change 60+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 62 = 12931#16 := by
      unfold half
      rw [show (image d)[62+1]!.toBitVec = 50#8 by rfl,
        show (image d)[62]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 62 = 25506435#32 := by
      unfold whole
      rw [show (image d)[62+3]!.toBitVec = 1#8 by rfl,
        show (image d)[62+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 62 % 2 = 0; decide,by change 62+2 ≤ 80; decide,by change 62+4 ≤ 80; decide,
      (congrArg isRVC h).trans rfl,g⟩
  · have h : half d 66 = 59542#16 := by
      unfold half
      rw [show (image d)[66+1]!.toBitVec = 232#8 by rfl,
        show (image d)[66]!.toBitVec = 150#8 by rfl]
      rfl
    exact ⟨by change 66 % 2 = 0; decide,by change 66+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 68 = 34058#16 := by
      unfold half
      rw [show (image d)[68+1]!.toBitVec = 133#8 by rfl,
        show (image d)[68]!.toBitVec = 10#8 by rfl]
      rfl
    exact ⟨by change 68 % 2 = 0; decide,by change 68+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · exact ⟨by change 70 % 2 = 0; decide,by change 70+2 ≤ 80; decide,by change 70+4 ≤ 80; decide,jalTag d,jalWord d⟩
  · have h : half d 74 = 24806#16 := by
      unfold half
      rw [show (image d)[74+1]!.toBitVec = 96#8 by rfl,
        show (image d)[74]!.toBitVec = 230#8 by rfl]
      rfl
    exact ⟨by change 74 % 2 = 0; decide,by change 74+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 76 = 24869#16 := by
      unfold half
      rw [show (image d)[76+1]!.toBitVec = 97#8 by rfl,
        show (image d)[76]!.toBitVec = 37#8 by rfl]
      rfl
    exact ⟨by change 76 % 2 = 0; decide,by change 76+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 78 = 32898#16 := by
      unfold half
      rw [show (image d)[78+1]!.toBitVec = 128#8 by rfl,
        show (image d)[78]!.toBitVec = 130#8 by rfl]
      rfl
    exact ⟨by change 78 % 2 = 0; decide,by change 78+2 ≤ 80; decide,(congrArg isRVC h).trans rfl,h⟩

end Libp2p.Reseed.RISCV64
