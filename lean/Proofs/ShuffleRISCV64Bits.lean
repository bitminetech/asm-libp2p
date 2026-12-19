import Models.ShuffleRISCV64Trace

noncomputable section
namespace Libp2p.Shuffle.RISCV64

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
  k.offset % 2 = 0 ∧ k.offset + 2 ≤ 84 ∧
    match k.encoding with
    | .compressed w => isRVC (half d k.offset) = true ∧ half d k.offset = w
    | .base w => k.offset + 4 ≤ 84 ∧ isRVC (half d k.offset) = false ∧ whole d k.offset = w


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

theorem bytesMatch (d : Relocation) (i : Nat) (hi : i < 32) : raw d (site d i) := by
  interval_cases i
  · have h : half d 0 = 29049#16 := by
      unfold half
      rw [show (image d)[0+1]!.toBitVec = 113#8 by rfl,
        show (image d)[0]!.toBitVec = 121#8 by rfl]
      rfl
    exact ⟨by change 0 % 2 = 0; decide,by change 0+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 2 = 62470#16 := by
      unfold half
      rw [show (image d)[2+1]!.toBitVec = 244#8 by rfl,
        show (image d)[2]!.toBitVec = 6#8 by rfl]
      rfl
    exact ⟨by change 2 % 2 = 0; decide,by change 2+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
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
    exact ⟨by change 4 % 2 = 0; decide,by change 4+2 ≤ 84; decide,by change 4+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 8 = 45827#16 := by
      unfold half
      rw [show (image d)[8+1]!.toBitVec = 179#8 by rfl,
        show (image d)[8]!.toBitVec = 3#8 by rfl]
      rfl
    have g : whole d 8 = 8762115#32 := by
      unfold whole
      rw [show (image d)[8+3]!.toBitVec = 0#8 by rfl,
        show (image d)[8+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 8 % 2 = 0; decide,by change 8+2 ≤ 84; decide,by change 8+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 12 = 650#16 := by
      unfold half
      rw [show (image d)[12+1]!.toBitVec = 2#8 by rfl,
        show (image d)[12]!.toBitVec = 138#8 by rfl]
      rfl
    exact ⟨by change 12 % 2 = 0; decide,by change 12+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 14 = 37546#16 := by
      unfold half
      rw [show (image d)[14+1]!.toBitVec = 146#8 by rfl,
        show (image d)[14]!.toBitVec = 170#8 by rfl]
      rfl
    exact ⟨by change 14 % 2 = 0; decide,by change 14+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 16 = 58418#16 := by
      unfold half
      rw [show (image d)[16+1]!.toBitVec = 228#8 by rfl,
        show (image d)[16]!.toBitVec = 50#8 by rfl]
      rfl
    exact ⟨by change 16 % 2 = 0; decide,by change 16+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 18 = 59414#16 := by
      unfold half
      rw [show (image d)[18+1]!.toBitVec = 232#8 by rfl,
        show (image d)[18]!.toBitVec = 22#8 by rfl]
      rfl
    exact ⟨by change 18 % 2 = 0; decide,by change 18+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 20 = 17285#16 := by
      unfold half
      rw [show (image d)[20+1]!.toBitVec = 67#8 by rfl,
        show (image d)[20]!.toBitVec = 133#8 by rfl]
      rfl
    exact ⟨by change 20 % 2 = 0; decide,by change 20+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 22 = 64099#16 := by
      unfold half
      rw [show (image d)[22+1]!.toBitVec = 250#8 by rfl,
        show (image d)[22]!.toBitVec = 99#8 by rfl]
      rfl
    have g : whole d 22 = 40106595#32 := by
      unfold whole
      rw [show (image d)[22+3]!.toBitVec = 2#8 by rfl,
        show (image d)[22+2]!.toBitVec = 99#8 by rfl,h]
      rfl
    exact ⟨by change 22 % 2 = 0; decide,by change 22+2 ≤ 84; decide,by change 22+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 26 = 57370#16 := by
      unfold half
      rw [show (image d)[26+1]!.toBitVec = 224#8 by rfl,
        show (image d)[26]!.toBitVec = 26#8 by rfl]
      rfl
    exact ⟨by change 26 % 2 = 0; decide,by change 26+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 28 = 4989#16 := by
      unfold half
      rw [show (image d)[28+1]!.toBitVec = 19#8 by rfl,
        show (image d)[28]!.toBitVec = 125#8 by rfl]
      rfl
    exact ⟨by change 28 % 2 = 0; decide,by change 28+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 30 = 60442#16 := by
      unfold half
      rw [show (image d)[30+1]!.toBitVec = 236#8 by rfl,
        show (image d)[30]!.toBitVec = 26#8 by rfl]
      rfl
    exact ⟨by change 30 % 2 = 0; decide,by change 30+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 32 = 25890#16 := by
      unfold half
      rw [show (image d)[32+1]!.toBitVec = 101#8 by rfl,
        show (image d)[32]!.toBitVec = 34#8 by rfl]
      rfl
    exact ⟨by change 32 % 2 = 0; decide,by change 32+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 34 = 34186#16 := by
      unfold half
      rw [show (image d)[34+1]!.toBitVec = 133#8 by rfl,
        show (image d)[34]!.toBitVec = 138#8 by rfl]
      rfl
    exact ⟨by change 34 % 2 = 0; decide,by change 34+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · exact ⟨by change 36 % 2 = 0; decide,by change 36+2 ≤ 84; decide,by change 36+4 ≤ 84; decide,jalTag d,jalWord d⟩
  · have h : half d 40 = 25218#16 := by
      unfold half
      rw [show (image d)[40+1]!.toBitVec = 98#8 by rfl,
        show (image d)[40]!.toBitVec = 130#8 by rfl]
      rfl
    exact ⟨by change 40 % 2 = 0; decide,by change 40+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 42 = 25538#16 := by
      unfold half
      rw [show (image d)[42+1]!.toBitVec = 99#8 by rfl,
        show (image d)[42]!.toBitVec = 194#8 by rfl]
      rfl
    exact ⟨by change 42 % 2 = 0; decide,by change 42+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 44 = 25442#16 := by
      unfold half
      rw [show (image d)[44+1]!.toBitVec = 99#8 by rfl,
        show (image d)[44]!.toBitVec = 98#8 by rfl]
      rfl
    exact ⟨by change 44 % 2 = 0; decide,by change 44+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 46 = 650#16 := by
      unfold half
      rw [show (image d)[46+1]!.toBitVec = 2#8 by rfl,
        show (image d)[46]!.toBitVec = 138#8 by rfl]
      rfl
    exact ⟨by change 46 % 2 = 0; decide,by change 46+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 48 = 37534#16 := by
      unfold half
      rw [show (image d)[48+1]!.toBitVec = 146#8 by rfl,
        show (image d)[48]!.toBitVec = 158#8 by rfl]
      rfl
    exact ⟨by change 48 % 2 = 0; decide,by change 48+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 50 = 7699#16 := by
      unfold half
      rw [show (image d)[50+1]!.toBitVec = 30#8 by rfl,
        show (image d)[50]!.toBitVec = 19#8 by rfl]
      rfl
    have g : whole d 50 = 2301459#32 := by
      unfold whole
      rw [show (image d)[50+3]!.toBitVec = 0#8 by rfl,
        show (image d)[50+2]!.toBitVec = 35#8 by rfl,h]
      rfl
    exact ⟨by change 50 % 2 = 0; decide,by change 50+2 ≤ 84; decide,by change 50+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 54 = 40478#16 := by
      unfold half
      rw [show (image d)[54+1]!.toBitVec = 158#8 by rfl,
        show (image d)[54]!.toBitVec = 30#8 by rfl]
      rfl
    exact ⟨by change 54 % 2 = 0; decide,by change 54+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 56 = 44675#16 := by
      unfold half
      rw [show (image d)[56+1]!.toBitVec = 174#8 by rfl,
        show (image d)[56]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 56 = 175747#32 := by
      unfold whole
      rw [show (image d)[56+3]!.toBitVec = 0#8 by rfl,
        show (image d)[56+2]!.toBitVec = 2#8 by rfl,h]
      rfl
    exact ⟨by change 56 % 2 = 0; decide,by change 56+2 ≤ 84; decide,by change 56+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 60 = 12035#16 := by
      unfold half
      rw [show (image d)[60+1]!.toBitVec = 47#8 by rfl,
        show (image d)[60]!.toBitVec = 3#8 by rfl]
      rfl
    have g : whole d 60 = 929539#32 := by
      unfold whole
      rw [show (image d)[60+3]!.toBitVec = 0#8 by rfl,
        show (image d)[60+2]!.toBitVec = 14#8 by rfl,h]
      rfl
    exact ⟨by change 60 % 2 = 0; decide,by change 60+2 ≤ 84; decide,by change 60+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 64 = 40995#16 := by
      unfold half
      rw [show (image d)[64+1]!.toBitVec = 160#8 by rfl,
        show (image d)[64]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 64 = 31629347#32 := by
      unfold whole
      rw [show (image d)[64+3]!.toBitVec = 1#8 by rfl,
        show (image d)[64+2]!.toBitVec = 226#8 by rfl,h]
      rfl
    exact ⟨by change 64 % 2 = 0; decide,by change 64+2 ≤ 84; decide,by change 64+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 68 = 8227#16 := by
      unfold half
      rw [show (image d)[68+1]!.toBitVec = 32#8 by rfl,
        show (image d)[68]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 68 = 31334435#32 := by
      unfold whole
      rw [show (image d)[68+3]!.toBitVec = 1#8 by rfl,
        show (image d)[68+2]!.toBitVec = 222#8 by rfl,h]
      rfl
    exact ⟨by change 68 % 2 = 0; decide,by change 68+2 ≤ 84; decide,by change 68+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 72 = 47089#16 := by
      unfold half
      rw [show (image d)[72+1]!.toBitVec = 183#8 by rfl,
        show (image d)[72]!.toBitVec = 241#8 by rfl]
      rfl
    exact ⟨by change 72 % 2 = 0; decide,by change 72+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 74 = 17665#16 := by
      unfold half
      rw [show (image d)[74+1]!.toBitVec = 69#8 by rfl,
        show (image d)[74]!.toBitVec = 1#8 by rfl]
      rfl
    exact ⟨by change 74 % 2 = 0; decide,by change 74+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 76 = 28834#16 := by
      unfold half
      rw [show (image d)[76+1]!.toBitVec = 112#8 by rfl,
        show (image d)[76]!.toBitVec = 162#8 by rfl]
      rfl
    exact ⟨by change 76 % 2 = 0; decide,by change 76+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 78 = 24901#16 := by
      unfold half
      rw [show (image d)[78+1]!.toBitVec = 97#8 by rfl,
        show (image d)[78]!.toBitVec = 69#8 by rfl]
      rfl
    exact ⟨by change 78 % 2 = 0; decide,by change 78+2 ≤ 84; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 80 = 32871#16 := by
      unfold half
      rw [show (image d)[80+1]!.toBitVec = 128#8 by rfl,
        show (image d)[80]!.toBitVec = 103#8 by rfl]
      rfl
    have g : whole d 80 = 32871#32 := by
      unfold whole
      rw [show (image d)[80+3]!.toBitVec = 0#8 by rfl,
        show (image d)[80+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 80 % 2 = 0; decide,by change 80+2 ≤ 84; decide,by change 80+4 ≤ 84; decide,(congrArg isRVC h).trans rfl,g⟩

end Libp2p.Shuffle.RISCV64
