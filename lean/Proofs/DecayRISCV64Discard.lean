import Proofs.DecayRISCV64RoundBits
import Proofs.DecayRISCV64Quantum

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

def bitWord (set : Bool) : Word := if set then 1 else 0

private theorem shl1 (v : Word) : shiftResult .SLLI v 1 = v <<< (1 : Nat) := rfl

private theorem high_read (v : Word) :
    shiftResult .SRLI v 63 = bitWord (v.getLsbD 63) := by
  change (v >>> (63 : Nat)) = _
  apply BitVec.eq_of_getLsbD_eq
  intro index bound
  rw [BitVec.getLsbD_ushiftRight]
  by_cases low : index = 0
  · subst index
    cases h : v.getLsbD 63 <;> simp [bitWord]
  · have outside : 64 ≤ 63 + index := by omega
    rw [BitVec.getLsbD_of_ge v _ outside]
    unfold bitWord
    split <;> simp [low]

private theorem high_after_left (v : Word) :
    (v <<< (1 : Nat)).getLsbD 63 = v.getLsbD 62 := by
  rw [BitVec.getLsbD_shiftLeft]
  rfl

private theorem shl_reg (v amount : Word) :
    registerResult .SLL v amount = v <<< (amount.toNat % 64) := by
  change v <<< (amount.extractLsb' 0 6).toNat = _
  rw [BitVec.extractLsb'_toNat]
  rfl

private theorem shr_reg (v amount : Word) :
    registerResult .SRL v amount = v >>> (amount.toNat % 64) := by
  change v >>> (amount.extractLsb' 0 6).toNat = _
  rw [BitVec.extractLsb'_toNat]
  rfl


set_option maxRecDepth 4096 in
theorem discard_low (s : ScalarState) (d : Nat) (pos : 0 < d) (lt : d < 64)
    (count : (s.read (r 30)).toNat = d) (boundary : s.read (r 29) = 64#64) :
    let out := exactShift (s.read (r 28)) (s.read (r 5)) d
    ∃ t, runUntil sites 334 8 304 s = some ([304, 308, 312, 316, 318, 322, 326, 330], t) ∧
      t.read (r 5) = out.kept ∧ t.read (r 29) = bitWord out.guard ∧
      (t.read (r 6) != 0) = out.sticky ∧ t.read (r 7) = bitWord out.next ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  let t1 := s.write (r 31) (registerResult .SUB (s.read (r 29)) (s.read (r 30)))
  have f304 : sites.find? (fun atSite => atSite.offset == 304) = some sites6[10] := rfl
  have a304 : scalarStep sites6[10] s = some (.offset 308, t1) := rfl
  let t2 := t1.write (r 6) (registerResult .SLL (t1.read (r 5)) (t1.read (r 31)))
  have f308 : sites.find? (fun atSite => atSite.offset == 308) = some sites6[11] := rfl
  have a308 : scalarStep sites6[11] t1 = some (.offset 312, t2) := rfl
  let t3 := t2.write (r 29) (shiftResult .SRLI (t2.read (r 6)) 63)
  have f312 : sites.find? (fun atSite => atSite.offset == 312) = some sites6[12] := rfl
  have a312 : scalarStep sites6[12] t2 = some (.offset 316, t3) := rfl
  let t4 := t3.write (r 6) (shiftResult .SLLI (t3.read (r 6)) 1)
  have f316 : sites.find? (fun atSite => atSite.offset == 316) = some sites6[13] := rfl
  have a316 : scalarStep sites6[13] t3 = some (.offset 318, t4) := rfl
  let t5 := t4.write (r 7) (shiftResult .SRLI (t4.read (r 6)) 63)
  have f318 : sites.find? (fun atSite => atSite.offset == 318) = some sites7[0] := rfl
  have a318 : scalarStep sites7[0] t4 = some (.offset 322, t5) := rfl
  let t6 := t5.write (r 5) (registerResult .SRL (t5.read (r 5)) (t5.read (r 30)))
  have f322 : sites.find? (fun atSite => atSite.offset == 322) = some sites7[1] := rfl
  have a322 : scalarStep sites7[1] t5 = some (.offset 326, t6) := rfl
  let t7 := t6.write (r 28) (registerResult .SLL (t6.read (r 28)) (t6.read (r 31)))
  have f326 : sites.find? (fun atSite => atSite.offset == 326) = some sites7[2] := rfl
  have a326 : scalarStep sites7[2] t6 = some (.offset 330, t7) := rfl
  let t8 := t7.write (r 5) (registerResult .OR (t7.read (r 5)) (t7.read (r 28)))
  have f330 : sites.find? (fun atSite => atSite.offset == 330) = some sites7[3] := rfl
  have a330 : scalarStep sites7[3] t7 = some (.offset 334, t8) := rfl
  have leftNat : (registerResult .SUB (s.read (r 29)) (s.read (r 30))).toNat = 64 - d := by
    change (s.read (r 29) - s.read (r 30)).toNat = _
    rw [boundary]
    have bound : s.read (r 30) ≤ 64#64 := by
      change (s.read (r 30)).toNat ≤ 64
      omega
    rw [BitVec.toNat_sub_of_le bound, count]
    rfl
  have leftSmall : 64 - d < 64 := by omega
  let shifted := s.read (r 5) <<< (64 - d)
  have left (x : Word) :
      registerResult .SLL x (registerResult .SUB (s.read (r 29)) (s.read (r 30))) = x <<< (64 - d) := by
    rw [shl_reg, leftNat, Nat.mod_eq_of_lt leftSmall]
  have right (x : Word) : registerResult .SRL x (s.read (r 30)) = x >>> d := by
    rw [shr_reg, count, Nat.mod_eq_of_lt lt]
  dsimp only
  rw [← low_shift _ _ _ pos lt]
  refine ⟨t8, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [runUntil_step (by decide) f304 a304,
      runUntil_step (by decide) f308 a308,
      runUntil_step (by decide) f312 a312,
      runUntil_step (by decide) f316 a316,
      runUntil_step (by decide) f318 a318,
      runUntil_step (by decide) f322 a322,
      runUntil_step (by decide) f326 a326,
      runUntil_step (by decide) f330 a330, runUntil_done]
    rfl
  · change (registerResult .SRL (s.read (r 5)) (s.read (r 30)) |||
      registerResult .SLL (s.read (r 28)) (registerResult .SUB (s.read (r 29)) (s.read (r 30)))) = _
    rw [right, left]
    rfl
  · change shiftResult .SRLI (registerResult .SLL (s.read (r 5))
        (registerResult .SUB (s.read (r 29)) (s.read (r 30)))) 63 = _
    rw [left, high_read]
    rfl
  · change (shiftResult .SLLI (registerResult .SLL (s.read (r 5))
        (registerResult .SUB (s.read (r 29)) (s.read (r 30)))) 1 != 0) = _
    rw [left, shl1]
    rfl
  · change shiftResult .SRLI (shiftResult .SLLI (registerResult .SLL (s.read (r 5))
        (registerResult .SUB (s.read (r 29)) (s.read (r 30)))) 1) 63 = _
    rw [left, shl1, high_read, high_after_left]
    rfl

set_option maxRecDepth 4096 in
theorem discard_mid (s : ScalarState) :
    let out := exactShift (s.read (r 28)) (s.read (r 5)) 64
    ∃ t, runUntil sites 334 5 288 s = some ([288, 292, 296, 300, 302], t) ∧
      t.read (r 5) = out.kept ∧ t.read (r 29) = bitWord out.guard ∧
      (t.read (r 6) != 0) = out.sticky ∧ t.read (r 7) = bitWord out.next ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  let t1 := s.write (r 29) (shiftResult .SRLI (s.read (r 5)) 63)
  have f288 : sites.find? (fun atSite => atSite.offset == 288) = some sites6[5] := rfl
  have a288 : scalarStep sites6[5] s = some (.offset 292, t1) := rfl
  let t2 := t1.write (r 6) (shiftResult .SLLI (t1.read (r 5)) 1)
  have f292 : sites.find? (fun atSite => atSite.offset == 292) = some sites6[6] := rfl
  have a292 : scalarStep sites6[6] t1 = some (.offset 296, t2) := rfl
  let t3 := t2.write (r 7) (shiftResult .SRLI (t2.read (r 6)) 63)
  have f296 : sites.find? (fun atSite => atSite.offset == 296) = some sites6[7] := rfl
  have a296 : scalarStep sites6[7] t2 = some (.offset 300, t3) := rfl
  let t4 := t3.write (r 5) (registerResult .ADD 0 (t3.read (r 28)))
  have f300 : sites.find? (fun atSite => atSite.offset == 300) = some sites6[8] := rfl
  have a300 : scalarStep sites6[8] t3 = some (.offset 302, t4) := rfl
  have f302 : sites.find? (fun atSite => atSite.offset == 302) = some sites6[9] := rfl
  have a302 : scalarStep sites6[9] t4 = some (.offset 334, t4) := rfl
  dsimp only
  rw [← middle_shift]
  refine ⟨t4, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [runUntil_step (by decide) f288 a288,
      runUntil_step (by decide) f292 a292,
      runUntil_step (by decide) f296 a296,
      runUntil_step (by decide) f300 a300,
      runUntil_step (by decide) f302 a302, runUntil_done]
    rfl
  · change (0#64 + s.read (r 28)) = _
    rw [BitVec.zero_add]
    rfl
  · change shiftResult .SRLI (s.read (r 5)) 63 = _
    rw [high_read]
    rfl
  · rfl
  · change shiftResult .SRLI (shiftResult .SLLI (s.read (r 5)) 1) 63 = _
    rw [shl1, high_read, high_after_left]
    rfl

set_option maxRecDepth 4096 in
theorem discard_high (s : ScalarState) (d : Nat) (large : 64 < d) (lt : d < 128)
    (count : (s.read (r 30)).toNat = d) (boundary : s.read (r 29) = 64#64) :
    let out := exactShift (s.read (r 28)) (s.read (r 5)) d
    ∃ path t, runUntil sites 334 13 246 s = some (path, t) ∧ 546 ∉ path ∧ 356 ∉ path ∧ 386 ∉ path ∧
      t.read (r 5) = out.kept ∧ t.read (r 29) = bitWord out.guard ∧
      (t.read (r 6) != 0) = out.sticky ∧ t.read (r 7) = bitWord out.next ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  let hi := s.read (r 28)
  let lo := s.read (r 5)
  let rem := registerResult .SUB (s.read (r 30)) (s.read (r 29))
  let countLeft := registerResult .SUB (s.read (r 29)) rem
  let shifted := registerResult .SLL hi countLeft
  let next := if rem = 1 then shiftResult .SRLI lo 63 else shiftResult .SRLI (shiftResult .SLLI shifted 1) 63

  let t1 := s.write (r 30) (rem)
  have f246 : sites.find? (fun x => x.offset == 246) = some sites5[7] := rfl
  have a246 : scalarStep sites5[7] s = some (.offset 250, t1) := rfl
  let t2 := t1.write (r 31) (countLeft)
  have f250 : sites.find? (fun x => x.offset == 250) = some sites5[8] := rfl
  have a250 : scalarStep sites5[8] t1 = some (.offset 254, t2) := rfl
  let t3 := t2.write (r 6) (shifted)
  have f254 : sites.find? (fun x => x.offset == 254) = some sites5[9] := rfl
  have a254 : scalarStep sites5[9] t2 = some (.offset 258, t3) := rfl
  let t4 := t3.write (r 29) (shiftResult .SRLI shifted 63)
  have f258 : sites.find? (fun x => x.offset == 258) = some sites5[10] := rfl
  have a258 : scalarStep sites5[10] t3 = some (.offset 262, t4) := rfl
  let t5 := t4.write (r 6) (shiftResult .SLLI shifted 1)
  have f262 : sites.find? (fun x => x.offset == 262) = some sites5[11] := rfl
  have a262 : scalarStep sites5[11] t4 = some (.offset 264, t5) := rfl
  let t6 := t5.write (r 7) (shiftResult .SRLI (shiftResult .SLLI shifted 1) 63)
  have f264 : sites.find? (fun x => x.offset == 264) = some sites5[12] := rfl
  have a264 : scalarStep sites5[12] t5 = some (.offset 268, t6) := rfl
  let t7 := t6.write (r 31) (1)
  have f268 : sites.find? (fun x => x.offset == 268) = some sites5[13] := rfl
  have a268 : scalarStep sites5[13] t6 = some (.offset 270, t7) := rfl
  let branch := if rem = 1 then t7.write (r 7) (shiftResult .SRLI lo 63) else t7
  let contaminated := registerResult .OR (shiftResult .SLLI shifted 1) lo
  let t8 := branch.write (r 6) contaminated
  let t := t8.write (r 5) (registerResult .SRL hi rem)
  have f270 : sites.find? (fun x => x.offset == 270) = some sites6[0] := rfl
  have f274 : sites.find? (fun x => x.offset == 274) = some sites6[1] := rfl
  have f278 : sites.find? (fun x => x.offset == 278) = some sites6[2] := rfl
  have f282 : sites.find? (fun x => x.offset == 282) = some sites6[3] := rfl
  have f286 : sites.find? (fun x => x.offset == 286) = some sites6[4] := rfl
  have a270 : scalarStep sites6[0] t7 =
      some (.offset (if rem != 1 then 278 else 274), t7) := rfl
  have a274 : scalarStep sites6[1] t7 = some (.offset 278, t7.write (r 7) (shiftResult .SRLI lo 63)) := rfl
  have a278 : scalarStep sites6[2] branch = some (.offset 282, t8) := by
    by_cases one : rem = 1
    · simp only [branch, if_pos one, t8]
      rfl
    · simp only [branch, if_neg one, t8]
      rfl
  have a282 : scalarStep sites6[3] t8 = some (.offset 286, t) := by
    by_cases one : rem = 1
    · simp only [t, t8, branch, if_pos one]
      rfl
    · simp only [t, t8, branch, if_neg one]
      rfl
  have a286 : scalarStep sites6[4] t = some (.offset 334, t) := rfl
  have remNat : rem.toNat = d - 64 := by
    have enough : 64#64 ≤ s.read (r 30) := by change 64 ≤ (s.read (r 30)).toNat; omega
    change (s.read (r 30) - s.read (r 29)).toNat = _
    rw [boundary, BitVec.toNat_sub_of_le enough, count]
    rfl
  have leftNat : countLeft.toNat = 64 - (d - 64) := by
    have small : rem ≤ 64#64 := by change rem.toNat ≤ 64; omega
    change (s.read (r 29) - rem).toNat = _
    rw [boundary, BitVec.toNat_sub_of_le small, remNat]
    rfl
  have shiftMath : shifted = hi <<< (64 - (d - 64)) := by
    change registerResult .SLL hi countLeft = _
    rw [shl_reg, leftNat, Nat.mod_eq_of_lt (by omega)]
  have keepMath : registerResult .SRL hi rem = hi >>> (d - 64) := by
    rw [shr_reg, remNat, Nat.mod_eq_of_lt (by omega)]
  have oneCase : rem = 1 ↔ d - 64 = 1 := by
    constructor
    · intro eq
      exact remNat.symm.trans (congrArg BitVec.toNat eq)
    · intro eq
      exact BitVec.eq_of_toNat_eq (remNat.trans eq)
  have chooseNext : next = bitWord ((highShift hi lo d).next) := by
    change (if rem = 1 then shiftResult .SRLI lo 63 else shiftResult .SRLI (shiftResult .SLLI shifted 1) 63) =
      bitWord (if d - 64 = 1 then lo.getLsbD 63 else (hi <<< (64 - (d - 64))).getLsbD 62)
    by_cases one : rem = 1
    · rw [if_pos one, if_pos (oneCase.mp one), high_read]
    · rw [if_neg one, if_neg (fun eq => one (oneCase.mpr eq)), shiftMath, shl1, high_read, high_after_left]
  dsimp only
  rw [← high_shift _ _ _ large lt]
  let path := [246,250,254,258,262,264,268,270] ++ (if rem = 1 then [274] else []) ++ [278,282,286]
  refine ⟨path, t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [runUntil_step (by decide) f246 a246, runUntil_step (by decide) f250 a250,
      runUntil_step (by decide) f254 a254, runUntil_step (by decide) f258 a258,
      runUntil_step (by decide) f262 a262, runUntil_step (by decide) f264 a264,
      runUntil_step (by decide) f268 a268, runUntil_step (by decide) f270 a270]
    by_cases one : rem = 1
    · rw [if_neg (by rw [one]; decide), runUntil_step (by decide) f274 a274,
        ← show branch = t7.write (r 7) (shiftResult .SRLI lo 63) from if_pos one,
        runUntil_step (by decide) f278 a278, runUntil_step (by decide) f282 a282,
        runUntil_step (by decide) f286 a286, runUntil_done]
      simp only [path, if_pos one]
      rfl
    · rw [if_pos (bne_iff_ne.mpr one), ← show branch = t7 from if_neg one,
        runUntil_step (by decide) f278 a278, runUntil_step (by decide) f282 a282,
        runUntil_step (by decide) f286 a286, runUntil_done]
      simp only [path, if_neg one]
      rfl
  · unfold path
    split <;> decide
  · unfold path
    split <;> decide
  · unfold path
    split <;> decide
  · change registerResult .SRL hi rem = _
    rw [keepMath]
    rfl
  · have base : t7.read (r 29) = shiftResult .SRLI shifted 63 := rfl
    have keeps : t.read (r 29) = t7.read (r 29) := by
      by_cases one : rem = 1 <;> first | simp only [t, t8, branch, if_pos one]; rfl | simp only [t, t8, branch, if_neg one]; rfl
    rw [keeps, base, shiftMath, high_read]
    rfl
  · change (contaminated != 0) = _
    unfold contaminated
    rw [shiftMath, shl1]
    rfl
  · have value : t.read (r 7) = next := by
      by_cases one : rem = 1 <;> first | simp only [t, t8, branch, next, if_pos one]; rfl | simp only [t, t8, branch, next, if_neg one]; rfl
    exact value.trans chooseNext
  · by_cases one : rem = 1 <;> first | simp only [t, t8, branch, if_pos one]; rfl | simp only [t, t8, branch, if_neg one]; rfl
  · by_cases one : rem = 1 <;> first | simp only [t, t8, branch, if_pos one]; rfl | simp only [t, t8, branch, if_neg one]; rfl
  · by_cases one : rem = 1 <;> first | simp only [t, t8, branch, if_pos one]; rfl | simp only [t, t8, branch, if_neg one]; rfl

private theorem signedLess (x y : Word) : branchTaken .BLT x y = decide (x.toInt < y.toInt) := rfl
private theorem signedAtLeast (x y : Word) : branchTaken .BGE x y = decide (y.toInt ≤ x.toInt) := rfl

def discardTarget (d : Nat) : Nat :=
  if d = 0 then 386 else if d < 64 then 304 else if d = 64 then 288 else if d < 128 then 246 else 382

set_option maxRecDepth 4096 in
theorem discard_select (s : ScalarState) (d : Nat) (bound : d ≤ 2148)
    (count : (s.read (r 30)).toNat = d) :
    ∃ path t, runUntil sites (discardTarget d) 6 222 s = some (path, t) ∧ 546 ∉ path ∧ 334 ∉ path ∧ 356 ∉ path ∧ 386 ∉ path ∧
      (d ≠ 0 → t.read (r 29) = 64#64) ∧
      t.read (r 5) = s.read (r 5) ∧ t.read (r 28) = s.read (r 28) ∧
      t.read (r 30) = s.read (r 30) ∧ t.read (r 12) = s.read (r 12) ∧
      t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) ∧ t.read (r 17) = s.read (r 17) := by
  let step64 := s.write (r 29) 64
  let step128 := step64.write (r 31) 128
  have f222 : sites.find? (fun x => x.offset == 222) = some sites5[1] := rfl
  have f226 : sites.find? (fun x => x.offset == 226) = some sites5[2] := rfl
  have f230 : sites.find? (fun x => x.offset == 230) = some sites5[3] := rfl
  have f234 : sites.find? (fun x => x.offset == 234) = some sites5[4] := rfl
  have f238 : sites.find? (fun x => x.offset == 238) = some sites5[5] := rfl
  have f242 : sites.find? (fun x => x.offset == 242) = some sites5[6] := rfl
  have toInt : (s.read (r 30)).toInt = Int.ofNat d := by
    rw [BitVec.toInt_eq_toNat_of_lt (by omega), count]
    rfl
  have a222 : scalarStep sites5[1] s = some (.offset (if d = 0 then 386 else 226), s) := by
    change some (StepTarget.offset (if s.read (r 30) == 0 then 386 else 226), s) = _
    have zero : s.read (r 30) = 0 ↔ d = 0 := by
      constructor
      · intro h
        exact count.symm.trans (congrArg BitVec.toNat h)
      · intro h
        exact BitVec.eq_of_toNat_eq (count.trans h)
    by_cases z : d = 0
    · rw [if_pos z, if_pos (beq_iff_eq.mpr (zero.mpr z))]
    · rw [if_neg z, if_neg (fun h => z (zero.mp (beq_iff_eq.mp h)))]
  have a226 : scalarStep sites5[2] s = some (.offset 230, step64) := rfl
  have a230 : scalarStep sites5[3] step64 = some (.offset (if d < 64 then 304 else 234), step64) := by
    change some (StepTarget.offset (if branchTaken .BLT (s.read (r 30)) 64 then 304 else 234), step64) = _
    rw [signedLess, toInt]
    change some (StepTarget.offset (if decide ((d : Int) < 64) then 304 else 234), step64) = _
    have same : ((d : Int) < 64) ↔ d < 64 := by omega
    simp only [decide_eq_true_eq, same]
  have a234 : scalarStep sites5[4] step64 = some (.offset (if d = 64 then 288 else 238), step64) := by
    change some (StepTarget.offset (if s.read (r 30) == 64 then 288 else 238), step64) = _
    have same : s.read (r 30) = 64 ↔ d = 64 := by
      constructor
      · intro h
        exact count.symm.trans (congrArg BitVec.toNat h)
      · intro h
        exact BitVec.eq_of_toNat_eq (count.trans h)
    simp only [beq_iff_eq, same]
  have a238 : scalarStep sites5[5] step64 = some (.offset 242, step128) := rfl
  have a242 : scalarStep sites5[6] step128 = some (.offset (if d < 128 then 246 else 382), step128) := by
    change some (StepTarget.offset (if branchTaken .BGE (s.read (r 30)) 128 then 382 else 246), step128) = _
    rw [signedAtLeast, toInt]
    change some (StepTarget.offset (if decide (128 ≤ (d : Int)) then 382 else 246), step128) = _
    by_cases h : d < 128
    · have unsigned : ¬ 128 ≤ (d : Int) := by omega
      rw [if_pos h, if_neg (fun ht => unsigned (of_decide_eq_true ht))]
    · have unsigned : 128 ≤ (d : Int) := by omega
      rw [if_neg h, if_pos (decide_eq_true unsigned)]
  by_cases zero : d = 0
  · refine ⟨[222], s, ?_, by decide, by decide, by decide, by decide, fun bad => (bad zero).elim, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [discardTarget, if_pos zero, runUntil_step (by decide) f222 a222, if_pos zero, runUntil_done]
    rfl
  by_cases low : d < 64
  · refine ⟨[222,226,230], step64, ?_, by decide, by decide, by decide, by decide, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [discardTarget, if_neg zero, if_pos low, runUntil_step (by decide) f222 a222, if_neg zero,
      runUntil_step (by decide) f226 a226, runUntil_step (by decide) f230 a230, if_pos low, runUntil_done]
    rfl
  by_cases middle : d = 64
  · refine ⟨[222,226,230,234], step64, ?_, by decide, by decide, by decide, by decide, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [discardTarget, if_neg zero, if_neg low, if_pos middle,
      runUntil_step (by decide) f222 a222, if_neg zero,
      runUntil_step (by decide) f226 a226, runUntil_step (by decide) f230 a230, if_neg low,
      runUntil_step (by decide) f234 a234, if_pos middle, runUntil_done]
    rfl
  by_cases high : d < 128
  · refine ⟨[222,226,230,234,238,242], step128, ?_, by decide, by decide, by decide, by decide, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [discardTarget, if_neg zero, if_neg low, if_neg middle, if_pos high,
      runUntil_step (by decide) f222 a222, if_neg zero,
      runUntil_step (by decide) f226 a226, runUntil_step (by decide) f230 a230, if_neg low,
      runUntil_step (by decide) f234 a234, if_neg middle, runUntil_step (by decide) f238 a238,
      runUntil_step (by decide) f242 a242, if_pos high, runUntil_done]
    rfl
  · refine ⟨[222,226,230,234,238,242], step128, ?_, by decide, by decide, by decide, by decide, fun _ => rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [discardTarget, if_neg zero, if_neg low, if_neg middle, if_neg high,
      runUntil_step (by decide) f222 a222, if_neg zero,
      runUntil_step (by decide) f226 a226, runUntil_step (by decide) f230 a230, if_neg low,
      runUntil_step (by decide) f234 a234, if_neg middle, runUntil_step (by decide) f238 a238,
      runUntil_step (by decide) f242 a242, if_neg high, runUntil_done]
    rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem discard_regular (s : ScalarState) (d : Nat) (positive : 0 < d) (bound : d < 128)
    (count : (s.read (r 30)).toNat = d) :
    let out := exactShift (s.read (r 28)) (s.read (r 5)) d
    ∃ fuel path t, runUntil sites 334 fuel 222 s = some (path, t) ∧ 546 ∉ path ∧ 356 ∉ path ∧ 386 ∉ path ∧
      t.read (r 5) = out.kept ∧ t.read (r 29) = bitWord out.guard ∧
      (t.read (r 6) != 0) = out.sticky ∧ t.read (r 7) = bitWord out.next ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  have nz : d ≠ 0 := by omega
  obtain ⟨selectedPath, start, choose, safeStart, through, below, beforePack, r29, r5, r28, r30, r12, r13, r14, _⟩ :=
    discard_select s d (by omega) count
  have readCount := (congrArg BitVec.toNat r30).trans count
  by_cases low : d < 64
  · have choose' : runUntil sites 304 6 222 s = some (selectedPath, start) := by
      simpa only [discardTarget, if_neg nz, if_pos low] using choose
    obtain ⟨t, run, kept, guard, sticky, afterGuard, arg, sign, exp⟩ :=
      discard_low start d positive low readCount (r29 nz)
    refine ⟨selectedPath.length + 8, selectedPath ++ [304,308,312,316,318,322,326,330], t, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, arg.trans r12, sign.trans r13, exp.trans r14⟩
    · rw [runUntil_continue choose' through 8, run]
      rfl
    · exact fun h => (List.mem_append.mp h).elim safeStart (by decide)
    · exact fun h => (List.mem_append.mp h).elim below (by decide)
    · exact fun h => (List.mem_append.mp h).elim beforePack (by decide)
    · rwa [r28, r5] at kept
    · rwa [r28, r5] at guard
    · rwa [r28, r5] at sticky
    · rwa [r28, r5] at afterGuard
  by_cases mid : d = 64
  · rw [mid] at nz low choose ⊢
    have choose' : runUntil sites 288 6 222 s = some (selectedPath, start) := by
      simpa only [discardTarget, if_neg nz, if_neg low, if_pos rfl] using choose
    obtain ⟨t, run, kept, guard, sticky, afterGuard, arg, sign, exp⟩ := discard_mid start
    refine ⟨selectedPath.length + 5, selectedPath ++ [288,292,296,300,302], t, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, arg.trans r12, sign.trans r13, exp.trans r14⟩
    · rw [runUntil_continue choose' through 5, run]
      rfl
    · exact fun h => (List.mem_append.mp h).elim safeStart (by decide)
    · exact fun h => (List.mem_append.mp h).elim below (by decide)
    · exact fun h => (List.mem_append.mp h).elim beforePack (by decide)
    · rwa [r28, r5] at kept
    · rwa [r28, r5] at guard
    · rwa [r28, r5] at sticky
    · rwa [r28, r5] at afterGuard
  · have choose' : runUntil sites 246 6 222 s = some (selectedPath, start) := by
      simpa only [discardTarget, if_neg nz, if_neg low, if_neg mid, if_pos bound] using choose
    obtain ⟨path, t, run, safe, safeHigh, safePack, kept, guard, sticky, afterGuard, arg, sign, exp⟩ :=
      discard_high start d (by omega) bound readCount (r29 nz)
    refine ⟨selectedPath.length + 13, selectedPath ++ path, t, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, arg.trans r12, sign.trans r13, exp.trans r14⟩
    · rw [runUntil_continue choose' through 13, run]
      rfl
    · exact fun h => (List.mem_append.mp h).elim safeStart safe
    · exact fun h => (List.mem_append.mp h).elim below safeHigh
    · exact fun h => (List.mem_append.mp h).elim beforePack safePack
    · rwa [r28, r5] at kept
    · rwa [r28, r5] at guard
    · rwa [r28, r5] at sticky
    · rwa [r28, r5] at afterGuard

theorem discard_round (s : ScalarState) (d : Nat) (positive : 0 < d) (bound : d < 128)
    (count : (s.read (r 30)).toNat = d)
    (retainedBound : (s.read (r 28) ++ s.read (r 5)).toNat / 2^d + 1 < 2^64) :
    let coeff := (s.read (r 28) ++ s.read (r 5)).toNat
    let shifted := exactShift (s.read (r 28)) (s.read (r 5)) d
    let increment := shifted.guard && (shifted.sticky || shifted.kept.toNat % 2 == 1)
    ∃ fuel path t, runUntil sites 356 fuel 222 s = some (path, t) ∧ 546 ∉ path ∧ 386 ∉ path ∧
      (t.read (r 5)).toNat = (round coeff (Int.ofNat d)).1 ∧
      t.read (r 17) = bitWord (round coeff (Int.ofNat d)).2 ∧
      t.read (r 6) = bitWord increment ∧ t.read (r 7) = bitWord shifted.next ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  obtain ⟨_, discarded, splitState, splitRun, safe, safeDiscard, safePack, kept, guard, sticky, next, arg, sign, exp⟩ :=
    discard_regular s d positive bound count
  let shifted := exactShift (s.read (r 28)) (s.read (r 5)) d
  have castGuard : splitState.read (r 29) = _ := guard
  obtain ⟨t, run, rounded, flags, increment, adjacent, keptArg, keptSign, keptExp⟩ :=
    round_bits_linked splitState shifted.guard castGuard
  rw [kept, sticky] at rounded increment
  rw [sticky] at flags
  have specification := round_shifted_reference (s.read (r 28)) (s.read (r 5)) d positive
    (by omega) retainedBound
  refine ⟨discarded.length + 6, discarded ++ [334,338,342,346,350,354], t, ?_, ?_, ?_, ?_, ?_,
    increment, adjacent.trans next, keptArg.trans arg, keptSign.trans sign, keptExp.trans exp⟩
  · rw [runUntil_continue splitRun safeDiscard 6, run]
    rfl
  · exact fun h => (List.mem_append.mp h).elim safe (by decide)
  · exact fun h => (List.mem_append.mp h).elim safePack (by decide)
  · exact (congrArg BitVec.toNat rounded).trans (congrArg Prod.fst specification)
  · exact flags.trans (congrArg bitWord (congrArg Prod.snd specification))

theorem discard_all (s : ScalarState) :
    ∃ t, runUntil sites 386 2 382 s = some ([382,384], t) ∧
      t.read (r 5) = 0 ∧ t.read (r 17) = 1 ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  let s1 := s.write (r 17) 1
  let t := s1.write (r 5) 0
  have f382 : sites.find? (fun x => x.offset == 382) = some sites8[4] := rfl
  have f384 : sites.find? (fun x => x.offset == 384) = some sites8[5] := rfl
  have a382 : scalarStep sites8[4] s = some (.offset 384, s1) := rfl
  have a384 : scalarStep sites8[5] s1 = some (.offset 386, t) := rfl
  refine ⟨t, ?_, rfl, rfl, rfl, rfl, rfl⟩
  rw [runUntil_step (by decide) f382 a382, runUntil_step (by decide) f384 a384, runUntil_done]
  rfl

theorem discard_extreme (s : ScalarState) (d : Nat) (count : (s.read (r 30)).toNat = d)
    (bound : d ≤ 2148) (allowed : d = 0 ∨ 128 ≤ d) :
    ∃ fuel path t, runUntil sites 386 fuel 222 s = some (path, t) ∧ 546 ∉ path ∧
      t.read (r 5) = (if d = 0 then s.read (r 5) else 0) ∧
      t.read (r 17) = (if d = 0 then s.read (r 17) else 1) ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  obtain ⟨pick, start, choose, safe, _, _, stops, _, lo, _, _, arg, sg, exp, flags⟩ :=
    discard_select s d bound count
  rcases allowed with zero | over
  · have selected : runUntil sites 386 6 222 s = some (pick, start) := by
      simpa only [discardTarget, if_pos zero] using choose
    exact ⟨6, pick, start, selected, safe, (if_pos zero).symm ▸ lo, (if_pos zero).symm ▸ flags, arg, sg, exp⟩
  · have nz : d ≠ 0 := by omega
    have selected : runUntil sites 382 6 222 s = some (pick, start) := by
      simpa only [discardTarget, if_neg nz, if_neg (show ¬d < 64 by omega),
        if_neg (show d ≠ 64 by omega), if_neg (show ¬d < 128 by omega)] using choose
    obtain ⟨t, rest, result, raised, arg', sign', expo'⟩ := discard_all start
    refine ⟨pick.length + 2, pick ++ [382,384], t, ?_, ?_, ?_, ?_, arg'.trans arg, sign'.trans sg, expo'.trans exp⟩
    · rw [runUntil_continue selected stops 2, rest]
      rfl
    · exact fun h => (List.mem_append.mp h).elim safe (by decide)
    · rwa [if_neg nz]
    · rwa [if_neg nz]

end Libp2p.Decay.RISCV64
