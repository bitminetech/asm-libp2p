import Models.PeerIdProtoRISCV64Trace

noncomputable section
namespace Libp2p.PeerIdProto.RISCV64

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
  k.offset % 2 = 0 ∧ k.offset + 2 ≤ 116 ∧
    match k.encoding with
    | .compressed w => isRVC (half d k.offset) = true ∧ half d k.offset = w
    | .base w => k.offset + 4 ≤ 116 ∧ isRVC (half d k.offset) = false ∧ whole d k.offset = w


theorem jalWord (d : Relocation) : whole d 104 = jumpWord d := by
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

theorem jalTag (d : Relocation) : isRVC (half d 104) = false := by
  have tag : (half d 104).setWidth 2 = 3#2 := by
    change (((jumpWord d >>> 8).setWidth 8 ++ (jumpWord d >>> 0).setWidth 8) : BitVec 16).setWidth 2 = _
    simp (config := {decide := true}) only [BitVec.setWidth_ushiftRight_eq_extractLsb,
      BitVec.setWidth_eq_extractLsb' (by decide : 2 ≤ 16),BitVec.extractLsb'_append_eq_of_add_le,
      BitVec.extractLsb'_extractLsb'_of_le, jumpWord]
    try rfl
  change (!((half d 104).setWidth 2 == 3#2)) = false
  rw [tag]; rfl

theorem bytesMatch (d : Relocation) (i : Nat) (hi : i < 31) : raw d (site d i) := by
  interval_cases i
  · have h : half d 0 = 4417#16 := by
      unfold half
      rw [show (image d)[0+1]!.toBitVec = 17#8 by rfl,
        show (image d)[0]!.toBitVec = 65#8 by rfl]
      rfl
    exact ⟨by change 0 % 2 = 0; decide,by change 0+2 ≤ 116; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 2 = 58374#16 := by
      unfold half
      rw [show (image d)[2+1]!.toBitVec = 228#8 by rfl,
        show (image d)[2]!.toBitVec = 6#8 by rfl]
      rfl
    exact ⟨by change 2 % 2 = 0; decide,by change 2+2 ≤ 116; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 4 = 12931#16 := by
      unfold half
      rw [show (image d)[4+1]!.toBitVec = 50#8 by rfl,
        show (image d)[4]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 4 = 17117827#32 := by
      unfold whole
      rw [show (image d)[4+3]!.toBitVec = 1#8 by rfl,
        show (image d)[4+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 4 % 2 = 0; decide,by change 4+2 ≤ 116; decide,by change 4+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 8 = 787#16 := by
      unfold half
      rw [show (image d)[8+1]!.toBitVec = 3#8 by rfl,
        show (image d)[8]!.toBitVec = 19#8 by rfl]
      rfl
    have g : whole d 8 = 44040979#32 := by
      unfold whole
      rw [show (image d)[8+3]!.toBitVec = 2#8 by rfl,
        show (image d)[8+2]!.toBitVec = 160#8 by rfl,h]
      rfl
    exact ⟨by change 8 % 2 = 0; decide,by change 8+2 ≤ 116; decide,by change 8+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 12 = 25187#16 := by
      unfold half
      rw [show (image d)[12+1]!.toBitVec = 98#8 by rfl,
        show (image d)[12]!.toBitVec = 99#8 by rfl]
      rfl
    have g : whole d 12 = 72573539#32 := by
      unfold whole
      rw [show (image d)[12+3]!.toBitVec = 4#8 by rfl,
        show (image d)[12+2]!.toBitVec = 83#8 by rfl,h]
      rfl
    exact ⟨by change 12 % 2 = 0; decide,by change 12+2 ≤ 116; decide,by change 12+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 16 = 37523#16 := by
      unfold half
      rw [show (image d)[16+1]!.toBitVec = 146#8 by rfl,
        show (image d)[16]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 16 = 58888851#32 := by
      unfold whole
      rw [show (image d)[16+3]!.toBitVec = 3#8 by rfl,
        show (image d)[16+2]!.toBitVec = 130#8 by rfl,h]
      rfl
    exact ⟨by change 16 % 2 = 0; decide,by change 16+2 ≤ 116; decide,by change 16+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 20 = 45091#16 := by
      unfold half
      rw [show (image d)[20+1]!.toBitVec = 176#8 by rfl,
        show (image d)[20]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 20 = 5615651#32 := by
      unfold whole
      rw [show (image d)[20+3]!.toBitVec = 0#8 by rfl,
        show (image d)[20+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 20 % 2 = 0; decide,by change 20+2 ≤ 116; decide,by change 20+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 24 = 12931#16 := by
      unfold half
      rw [show (image d)[24+1]!.toBitVec = 50#8 by rfl,
        show (image d)[24]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 24 = 25506435#32 := by
      unfold whole
      rw [show (image d)[24+3]!.toBitVec = 1#8 by rfl,
        show (image d)[24+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 24 % 2 = 0; decide,by change 24+2 ≤ 116; decide,by change 24+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 28 = 46115#16 := by
      unfold half
      rw [show (image d)[28+1]!.toBitVec = 180#8 by rfl,
        show (image d)[28]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 28 = 5616675#32 := by
      unfold whole
      rw [show (image d)[28+3]!.toBitVec = 0#8 by rfl,
        show (image d)[28+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 28 % 2 = 0; decide,by change 28+2 ≤ 116; decide,by change 28+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 32 = 12931#16 := by
      unfold half
      rw [show (image d)[32+1]!.toBitVec = 50#8 by rfl,
        show (image d)[32]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 32 = 33895043#32 := by
      unfold whole
      rw [show (image d)[32+3]!.toBitVec = 2#8 by rfl,
        show (image d)[32+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 32 % 2 = 0; decide,by change 32+2 ≤ 116; decide,by change 32+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 36 = 47139#16 := by
      unfold half
      rw [show (image d)[36+1]!.toBitVec = 184#8 by rfl,
        show (image d)[36]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 36 = 5617699#32 := by
      unfold whole
      rw [show (image d)[36+3]!.toBitVec = 0#8 by rfl,
        show (image d)[36+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 36 % 2 = 0; decide,by change 36+2 ≤ 116; decide,by change 36+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 40 = 12931#16 := by
      unfold half
      rw [show (image d)[40+1]!.toBitVec = 50#8 by rfl,
        show (image d)[40]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 40 = 42283651#32 := by
      unfold whole
      rw [show (image d)[40+3]!.toBitVec = 2#8 by rfl,
        show (image d)[40+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 40 % 2 = 0; decide,by change 40+2 ≤ 116; decide,by change 40+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 44 = 48163#16 := by
      unfold half
      rw [show (image d)[44+1]!.toBitVec = 188#8 by rfl,
        show (image d)[44]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 44 = 5618723#32 := by
      unfold whole
      rw [show (image d)[44+3]!.toBitVec = 0#8 by rfl,
        show (image d)[44+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 44 % 2 = 0; decide,by change 44+2 ≤ 116; decide,by change 44+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 48 = 12931#16 := by
      unfold half
      rw [show (image d)[48+1]!.toBitVec = 50#8 by rfl,
        show (image d)[48]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 48 = 50672259#32 := by
      unfold whole
      rw [show (image d)[48+3]!.toBitVec = 3#8 by rfl,
        show (image d)[48+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 48 % 2 = 0; decide,by change 48+2 ≤ 116; decide,by change 48+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 52 = 45091#16 := by
      unfold half
      rw [show (image d)[52+1]!.toBitVec = 176#8 by rfl,
        show (image d)[52]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 52 = 39170083#32 := by
      unfold whole
      rw [show (image d)[52+3]!.toBitVec = 2#8 by rfl,
        show (image d)[52+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 52 % 2 = 0; decide,by change 52+2 ≤ 116; decide,by change 52+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 56 = 12931#16 := by
      unfold half
      rw [show (image d)[56+1]!.toBitVec = 50#8 by rfl,
        show (image d)[56]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 56 = 59060867#32 := by
      unfold whole
      rw [show (image d)[56+3]!.toBitVec = 3#8 by rfl,
        show (image d)[56+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 56 % 2 = 0; decide,by change 56+2 ≤ 116; decide,by change 56+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 60 = 46115#16 := by
      unfold half
      rw [show (image d)[60+1]!.toBitVec = 180#8 by rfl,
        show (image d)[60]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 60 = 39171107#32 := by
      unfold whole
      rw [show (image d)[60+3]!.toBitVec = 2#8 by rfl,
        show (image d)[60+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 60 % 2 = 0; decide,by change 60+2 ≤ 116; decide,by change 60+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 64 = 12931#16 := by
      unfold half
      rw [show (image d)[64+1]!.toBitVec = 50#8 by rfl,
        show (image d)[64]!.toBitVec = 131#8 by rfl]
      rfl
    have g : whole d 64 = 67449475#32 := by
      unfold whole
      rw [show (image d)[64+3]!.toBitVec = 4#8 by rfl,
        show (image d)[64+2]!.toBitVec = 5#8 by rfl,h]
      rfl
    exact ⟨by change 64 % 2 = 0; decide,by change 64+2 ≤ 116; decide,by change 64+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 68 = 47139#16 := by
      unfold half
      rw [show (image d)[68+1]!.toBitVec = 184#8 by rfl,
        show (image d)[68]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 68 = 39172131#32 := by
      unfold whole
      rw [show (image d)[68+3]!.toBitVec = 2#8 by rfl,
        show (image d)[68+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 68 % 2 = 0; decide,by change 68+2 ≤ 116; decide,by change 68+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 72 = 1299#16 := by
      unfold half
      rw [show (image d)[72+1]!.toBitVec = 5#8 by rfl,
        show (image d)[72]!.toBitVec = 19#8 by rfl]
      rfl
    have g : whole d 72 = 1299#32 := by
      unfold whole
      rw [show (image d)[72+3]!.toBitVec = 0#8 by rfl,
        show (image d)[72+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 72 % 2 = 0; decide,by change 72+2 ≤ 116; decide,by change 72+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 76 = 111#16 := by
      unfold half
      rw [show (image d)[76+1]!.toBitVec = 0#8 by rfl,
        show (image d)[76]!.toBitVec = 111#8 by rfl]
      rfl
    have g : whole d 76 = 33554543#32 := by
      unfold whole
      rw [show (image d)[76+3]!.toBitVec = 2#8 by rfl,
        show (image d)[76+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 76 % 2 = 0; decide,by change 76+2 ≤ 116; decide,by change 76+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 80 = 659#16 := by
      unfold half
      rw [show (image d)[80+1]!.toBitVec = 2#8 by rfl,
        show (image d)[80]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 80 = 33555091#32 := by
      unfold whole
      rw [show (image d)[80+3]!.toBitVec = 2#8 by rfl,
        show (image d)[80+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 80 % 2 = 0; decide,by change 80+2 ≤ 116; decide,by change 80+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 84 = 37523#16 := by
      unfold half
      rw [show (image d)[84+1]!.toBitVec = 146#8 by rfl,
        show (image d)[84]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 84 = 8557203#32 := by
      unfold whole
      rw [show (image d)[84+3]!.toBitVec = 0#8 by rfl,
        show (image d)[84+2]!.toBitVec = 130#8 by rfl,h]
      rfl
    exact ⟨by change 84 % 2 = 0; decide,by change 84+2 ≤ 116; decide,by change 84+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 88 = 33427#16 := by
      unfold half
      rw [show (image d)[88+1]!.toBitVec = 130#8 by rfl,
        show (image d)[88]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 88 = 19038867#32 := by
      unfold whole
      rw [show (image d)[88+3]!.toBitVec = 1#8 by rfl,
        show (image d)[88+2]!.toBitVec = 34#8 by rfl,h]
      rfl
    exact ⟨by change 88 % 2 = 0; decide,by change 88+2 ≤ 116; decide,by change 88+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 92 = 37523#16 := by
      unfold half
      rw [show (image d)[92+1]!.toBitVec = 146#8 by rfl,
        show (image d)[92]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 92 = 50500243#32 := by
      unfold whole
      rw [show (image d)[92+3]!.toBitVec = 3#8 by rfl,
        show (image d)[92+2]!.toBitVec = 2#8 by rfl,h]
      rfl
    exact ⟨by change 92 % 2 = 0; decide,by change 92+2 ≤ 116; decide,by change 92+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 96 = 45091#16 := by
      unfold half
      rw [show (image d)[96+1]!.toBitVec = 176#8 by rfl,
        show (image d)[96]!.toBitVec = 35#8 by rfl]
      rfl
    have g : whole d 96 = 5615651#32 := by
      unfold whole
      rw [show (image d)[96+3]!.toBitVec = 0#8 by rfl,
        show (image d)[96+2]!.toBitVec = 85#8 by rfl,h]
      rfl
    exact ⟨by change 96 % 2 = 0; decide,by change 96+2 ≤ 116; decide,by change 96+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · have h : half d 100 = 34195#16 := by
      unfold half
      rw [show (image d)[100+1]!.toBitVec = 133#8 by rfl,
        show (image d)[100]!.toBitVec = 147#8 by rfl]
      rfl
    have g : whole d 100 = 8750483#32 := by
      unfold whole
      rw [show (image d)[100+3]!.toBitVec = 0#8 by rfl,
        show (image d)[100+2]!.toBitVec = 133#8 by rfl,h]
      rfl
    exact ⟨by change 100 % 2 = 0; decide,by change 100+2 ≤ 116; decide,by change 100+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩
  · exact ⟨by change 104 % 2 = 0; decide,by change 104+2 ≤ 116; decide,by change 104+4 ≤ 116; decide,jalTag d,jalWord d⟩
  · have h : half d 108 = 24738#16 := by
      unfold half
      rw [show (image d)[108+1]!.toBitVec = 96#8 by rfl,
        show (image d)[108]!.toBitVec = 162#8 by rfl]
      rfl
    exact ⟨by change 108 % 2 = 0; decide,by change 108+2 ≤ 116; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 110 = 321#16 := by
      unfold half
      rw [show (image d)[110+1]!.toBitVec = 1#8 by rfl,
        show (image d)[110]!.toBitVec = 65#8 by rfl]
      rfl
    exact ⟨by change 110 % 2 = 0; decide,by change 110+2 ≤ 116; decide,(congrArg isRVC h).trans rfl,h⟩
  · have h : half d 112 = 32871#16 := by
      unfold half
      rw [show (image d)[112+1]!.toBitVec = 128#8 by rfl,
        show (image d)[112]!.toBitVec = 103#8 by rfl]
      rfl
    have g : whole d 112 = 32871#32 := by
      unfold whole
      rw [show (image d)[112+3]!.toBitVec = 0#8 by rfl,
        show (image d)[112+2]!.toBitVec = 0#8 by rfl,h]
      rfl
    exact ⟨by change 112 % 2 = 0; decide,by change 112+2 ≤ 116; decide,by change 112+4 ≤ 116; decide,(congrArg isRVC h).trans rfl,g⟩

end Libp2p.PeerIdProto.RISCV64
