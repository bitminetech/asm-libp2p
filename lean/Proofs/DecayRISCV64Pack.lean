import Proofs.DecayRISCV64Discard
import Proofs.DecayRISCV64Special

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

def addUnderflow (s : ScalarState) : Bool :=
  s.read (r 14) == 1 && s.read (r 6) != 0 && s.read (r 7) == 0 && s.read (r 5) == (2^52 : Word)

set_option maxRecDepth 4096 in
theorem carry_flags_linked (s : ScalarState) :
    ∃ path t, runUntil sites 386 9 356 s = some (path, t) ∧ 546 ∉ path ∧
      t.read (r 17) = (if addUnderflow s then s.read (r 17) ||| 2 else s.read (r 17)) ∧
      t.read (r 5) = s.read (r 5) ∧ t.read (r 12) = s.read (r 12) ∧
      t.read (r 13) = s.read (r 13) ∧ t.read (r 14) = s.read (r 14) := by
  let s1 := s.write (r 31) 1
  let s2 := s1.write (r 31) (2^52 : Word)
  let t := s2.write (r 17) (s.read (r 17) ||| 2)
  have f356 : sites.find? (fun x => x.offset == 356) = some sites7[10] := rfl
  have f358 : sites.find? (fun x => x.offset == 358) = some sites7[11] := rfl
  have f362 : sites.find? (fun x => x.offset == 362) = some sites7[12] := rfl
  have f366 : sites.find? (fun x => x.offset == 366) = some sites7[13] := rfl
  have f370 : sites.find? (fun x => x.offset == 370) = some sites8[0] := rfl
  have f372 : sites.find? (fun x => x.offset == 372) = some sites8[1] := rfl
  have f376 : sites.find? (fun x => x.offset == 376) = some sites8[2] := rfl
  have f380 : sites.find? (fun x => x.offset == 380) = some sites8[3] := rfl
  have a356 : scalarStep sites7[10] s = some (.offset 358, s1) := rfl
  have a358 : scalarStep sites7[11] s1 = some (.offset (if s.read (r 14) == 1 then 362 else 386), s1) := by
    change some (StepTarget.offset (if s.read (r 14) != 1 then 386 else 362), s1) = _
    unfold bne
    cases (s.read (r 14) == 1) <;> rfl
  have a362 : scalarStep sites7[12] s1 = some (.offset (if s.read (r 6) != 0 then 366 else 386), s1) := by
    change some (StepTarget.offset (if s.read (r 6) == 0 then 386 else 366), s1) = _
    unfold bne
    cases (s.read (r 6) == 0) <;> rfl
  have a366 : scalarStep sites7[13] s1 = some (.offset (if s.read (r 7) == 0 then 370 else 386), s1) := by
    change some (StepTarget.offset (if s.read (r 7) != 0 then 386 else 370), s1) = _
    unfold bne
    cases (s.read (r 7) == 0) <;> rfl
  have a370 : scalarStep sites8[0] s1 = some (.offset 372, s2) := by
    change some (StepTarget.offset 372, s1.write (r 31) (shiftResult .SLLI 1 52)) = _
    have mask : shiftResult .SLLI 1 52 = (2^52 : Word) := by decide +kernel
    rw [mask]
  have a372 : scalarStep sites8[1] s2 = some (.offset (if s.read (r 5) == (2^52 : Word) then 376 else 386), s2) := by
    change some (StepTarget.offset (if s.read (r 5) != (2^52 : Word) then 386 else 376), s2) = _
    unfold bne
    cases (s.read (r 5) == (2^52 : Word)) <;> rfl
  have a376 : scalarStep sites8[2] s2 = some (.offset 380, t) := rfl
  have a380 : scalarStep sites8[3] t = some (.offset 386, t) := rfl
  rw [runUntil_step (by decide) f356 a356, runUntil_step (by decide) f358 a358]
  unfold addUnderflow
  by_cases exp : (s.read (r 14) == 1) = true
  · rw [if_pos exp, exp]
    rw [runUntil_step (by decide) f362 a362]
    by_cases increment : (s.read (r 6) != 0) = true
    · rw [if_pos increment, increment, runUntil_step (by decide) f366 a366]
      by_cases next : (s.read (r 7) == 0) = true
      · rw [if_pos next, next, runUntil_step (by decide) f370 a370, runUntil_step (by decide) f372 a372]
        by_cases result : (s.read (r 5) == (2^52 : Word)) = true
        · rw [if_pos result, result, runUntil_step (by decide) f376 a376,
            runUntil_step (by decide) f380 a380, runUntil_done]
          exact ⟨[356,358,362,366,370,372,376,380], t, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩
        · rw [if_neg result, show (s.read (r 5) == (2^52 : Word)) = false from Bool.eq_false_iff.mpr result,
            runUntil_done]
          exact ⟨[356,358,362,366,370,372], s2, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩
      · rw [if_neg next, show (s.read (r 7) == 0) = false from Bool.eq_false_iff.mpr next,
          runUntil_done]
        exact ⟨[356,358,362,366], s1, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩
    · rw [if_neg increment, show (s.read (r 6) != 0) = false from Bool.eq_false_iff.mpr increment,
        runUntil_done]
      exact ⟨[356,358,362], s1, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩
  · rw [if_neg exp, show (s.read (r 14) == 1) = false from Bool.eq_false_iff.mpr exp, runUntil_done]
    exact ⟨[356,358], s1, rfl, by decide, rfl, rfl, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
private theorem assemble (negative : Bool) (e f : Word)
    (exp : e.toNat < 2048) (frac : f.toNat < 2^52) :
    (f ||| (e <<< (52 : Nat))) ||| signWord negative = encode negative e.toNat f.toNat := by
  let signPart := if negative then 2^63 else 0
  have shifted : BitVec.ofNat 64 (e.toNat * 2^52) = e <<< (52 : Nat) := by
    rw [BitVec.ofNat_mul, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.shiftLeft_eq_mul_twoPow]
    rfl
  have combo : f.toNat ||| e.toNat * 2^52 = e.toNat * 2^52 + f.toNat := by
    rw [Nat.or_comm, Nat.mul_comm e.toNat]
    exact (Nat.two_pow_add_eq_or_of_lt frac e.toNat).symm
  have comboBound : e.toNat * 2^52 + f.toNat < 2^63 := by omega
  have signBits : BitVec.ofNat 64 signPart = signWord negative := by cases negative <;> rfl
  have finalBits : (e.toNat * 2^52 + f.toNat) ||| signPart =
      signPart + e.toNat * 2^52 + f.toNat := by
    cases negative
    · simp [signPart]
    · change (e.toNat * 2^52 + f.toNat) ||| 2^63 = _
      rw [Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt comboBound 1]
      simp [signPart, Nat.add_assoc]
  calc
    _ = BitVec.ofNat 64 ((f.toNat ||| e.toNat * 2^52) ||| signPart) := by
      rw [BitVec.ofNat_or, BitVec.ofNat_or, shifted, signBits, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    _ = _ := by rw [combo, finalBits]; rfl

def carryAmount (rounded : Nat) : Nat := if 2^53 ≤ rounded then 1 else 0

def packedValue (negative : Bool) (biased rounded : Nat) : Word :=
  if rounded < 2^52 then encode negative 0 rounded
  else
    let carry := carryAmount rounded
    if 2047 ≤ biased + carry then encode negative 2047 0
    else encode negative (biased + carry) ((rounded / 2^carry) % 2^52)

def packedFlags (biased rounded : Nat) (flags : Word) : Word :=
  if rounded < 2^52 then flags ||| (flags <<< (1 : Nat))
  else if 2047 ≤ biased + carryAmount rounded then 5 else flags

private theorem lower_fraction (word : Word) :
    (((word <<< (12 : Nat)) >>> (12 : Nat))).toNat = word.toNat % 2^52 :=
  fraction_field word

private theorem shift_immediate (word : Word) (k : BitVec 6) :
    shiftResult .SRLI word k = word >>> k.toNat := by
  have packed : Sail.BitVec.extractLsb k 5 0 = k := by
    change k.extractLsb' 0 6 = k
    exact BitVec.extractLsb'_eq_self
  unfold shiftResult
  rw [show (LeanRV64D.Functions.log2_xlen - 1 : Int).toNat = 5 from rfl, packed]
  rfl

private theorem shift_right (value amount : Word) :
    registerResult .SRL value amount = value >>> (amount.toNat % 64) := by
  change value >>> (amount.extractLsb' 0 6).toNat = _
  rw [BitVec.extractLsb'_toNat]
  rfl

private theorem shift_up (value : Word) (n : BitVec 6) :
    shiftResult .SLLI value n = value <<< n.toNat := by
  have packed : Sail.BitVec.extractLsb n 5 0 = n := by
    change n.extractLsb' 0 6 = n
    exact BitVec.extractLsb'_eq_self
  unfold shiftResult
  rw [show (LeanRV64D.Functions.log2_xlen - 1 : Int).toNat = 5 from rfl, packed]
  rfl

private theorem signed_ge (x y : Word) : branchTaken .BGE x y = decide (y.toInt ≤ x.toInt) := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem packed_linked (s : ScalarState) (negative : Bool) (biased rounded : Nat)
    (readRounded : (s.read (r 5)).toNat = rounded) (fits : rounded ≤ 2^53)
    (readBiased : (s.read (r 14)).toNat = biased) (bound : biased ≤ 4096)
    (signField : s.read (r 13) = signWord negative) :
    ∃ fuel path t, runUntil sites 504 fuel 386 s = some (path, t) ∧ 546 ∉ path ∧
      t.read (r 5) = packedValue negative biased rounded ∧
      t.read (r 17) = packedFlags biased rounded (s.read (r 17)) ∧
      t.read (r 12) = s.read (r 12) := by
  let phase := shiftResult .SRLI (s.read (r 5)) 52
  let s1 := s.write (r 6) phase
  have f386 : sites.find? (fun x => x.offset == 386) = some sites8[6] := rfl
  have f390 : sites.find? (fun x => x.offset == 390) = some sites8[7] := rfl
  have a386 : scalarStep sites8[6] s = some (.offset 390, s1) := rfl
  have a390 : scalarStep sites8[7] s1 = some (.offset (if phase == 0 then 426 else 394), s1) := rfl
  have phaseNat : phase.toNat = rounded / 2^52 := by
    change (shiftResult .SRLI (s.read (r 5)) 52).toNat = _
    rw [shift_immediate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, readRounded]
    rfl
  have minNormal : (phase == 0) = true ↔ rounded < 2^52 := by
    rw [beq_iff_eq]
    constructor
    · intro eq
      have h : rounded / 2^52 = 0 := phaseNat.symm.trans (congrArg BitVec.toNat eq)
      omega
    · intro h
      exact BitVec.eq_of_toNat_eq (phaseNat.trans (Nat.div_eq_of_lt h))
  by_cases sub : rounded < 2^52
  · let flags := shiftResult .SLLI (s.read (r 17)) 1
    let s2 := s1.write (r 6) flags
    let s3 := s2.write (r 17) (s.read (r 17) ||| flags)
    let t := s3.write (r 5) (s.read (r 5) ||| s.read (r 13))
    have f426 : sites.find? (fun x => x.offset == 426) = some sites9[4] := rfl
    have f430 : sites.find? (fun x => x.offset == 430) = some sites9[5] := rfl
    have f434 : sites.find? (fun x => x.offset == 434) = some sites9[6] := rfl
    have f448 : sites.find? (fun x => x.offset == 448) = some sites9[12] := rfl
    have f452 : sites.find? (fun x => x.offset == 452) = some sites9[13] := rfl
    have a426 : scalarStep sites9[4] s1 = some (.offset 430, s2) := rfl
    have a430 : scalarStep sites9[5] s2 = some (.offset 434, s3) := rfl
    have a434 : scalarStep sites9[6] s3 = some (.offset 448, s3) := rfl
    have a448 : scalarStep sites9[12] s3 = some (.offset 452, t) := rfl
    have a452 : scalarStep sites9[13] t = some (.offset 504, t) := rfl
    refine ⟨7, [386,390,426,430,434,448,452], t, ?_, by decide, ?_, ?_, rfl⟩
    · rw [runUntil_step (by decide) f386 a386, runUntil_step (by decide) f390 a390, if_pos (minNormal.mpr sub),
        runUntil_step (by decide) f426 a426, runUntil_step (by decide) f430 a430,
        runUntil_step (by decide) f434 a434, runUntil_step (by decide) f448 a448,
        runUntil_step (by decide) f452 a452, runUntil_done]
      rfl
    · change s.read (r 5) ||| s.read (r 13) = _
      rw [signField, packedValue, if_pos sub, ← readRounded]
      have packed := assemble negative 0 (s.read (r 5)) (by decide) (readRounded ▸ sub)
      have z : (0 : Word) <<< (52 : Nat) = 0#64 := by decide +kernel
      rw [z, BitVec.or_zero] at packed
      exact packed
    · change s.read (r 17) ||| shiftResult .SLLI (s.read (r 17)) 1 = _
      rw [packedFlags, if_pos sub, shift_up]
      rfl
  · let c := shiftResult .SRLI phase 1
    let s2 := s1.write (r 6) c
    let packedExponent := s.read (r 14) + c
    let s3 := s2.write (r 14) packedExponent
    let coeff := registerResult .SRL (s.read (r 5)) c
    let s4 := s3.write (r 5) coeff
    let s5 := s4.write (r 6) 2047
    have f394 : sites.find? (fun x => x.offset == 394) = some sites8[8] := rfl
    have f398 : sites.find? (fun x => x.offset == 398) = some sites8[9] := rfl
    have f400 : sites.find? (fun x => x.offset == 400) = some sites8[10] := rfl
    have f404 : sites.find? (fun x => x.offset == 404) = some sites8[11] := rfl
    have f408 : sites.find? (fun x => x.offset == 408) = some sites8[12] := rfl
    have a394 : scalarStep sites8[8] s1 = some (.offset 398, s2) := rfl
    have a398 : scalarStep sites8[9] s2 = some (.offset 400, s3) := rfl
    have a400 : scalarStep sites8[10] s3 = some (.offset 404, s4) := rfl
    have a404 : scalarStep sites8[11] s4 = some (.offset 408, s5) := rfl
    have a408 : scalarStep sites8[12] s5 =
        some (.offset (if branchTaken .BGE packedExponent 2047 then 436 else 412), s5) := rfl
    have cNat : c.toNat = carryAmount rounded := by
      change (shiftResult .SRLI phase 1).toNat = _
      rw [shift_immediate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, phaseNat]
      change rounded / 2^52 / 2 = _
      rw [Nat.div_div_eq_div_mul]
      by_cases carry : 2^53 ≤ rounded
      · rw [carryAmount, if_pos carry]
        omega
      · rw [carryAmount, if_neg carry]
        omega
    have smallCarry : carryAmount rounded ≤ 1 := by unfold carryAmount; split <;> decide
    have expNat : packedExponent.toNat = biased + carryAmount rounded := by
      change (s.read (r 14) + c).toNat = _
      rw [BitVec.toNat_add, readBiased, cNat, Nat.mod_eq_of_lt (by omega)]
    have cond : branchTaken .BGE packedExponent 2047 = decide (2047 ≤ biased + carryAmount rounded) := by
      rw [signed_ge, BitVec.toInt_eq_toNat_of_lt (x := packedExponent) (by omega), expNat]
      change decide (2047 ≤ (↑(biased + carryAmount rounded) : Int)) = _
      congr 1
      exact propext (by omega)
    have coefNat : coeff.toNat = rounded / 2^carryAmount rounded := by
      change (registerResult .SRL (s.read (r 5)) c).toNat = _
      rw [shift_right, cNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow, readRounded]
    let before := [386,390,394,398,400,404,408]
    have toPack :
        (runUntil sites 504 13 386 s) =
          (runUntil sites 504 6 (if 2047 ≤ biased + carryAmount rounded then 436 else 412) s5).map
            (fun next => (before ++ next.1, next.2)) := by
      rw [runUntil_step (by decide) f386 a386, runUntil_step (by decide) f390 a390,
        if_neg (fun h => sub (minNormal.mp h)), runUntil_step (by decide) f394 a394,
        runUntil_step (by decide) f398 a398, runUntil_step (by decide) f400 a400,
        runUntil_step (by decide) f404 a404, runUntil_step (by decide) f408 a408, cond]
      by_cases overflow : 2047 ≤ biased + carryAmount rounded
      · rw [if_pos overflow, if_pos (decide_eq_true overflow)]
        cases (runUntil sites 504 6 436 s5) <;> rfl
      · rw [if_neg overflow, if_neg (fun h => overflow (of_decide_eq_true h))]
        cases (runUntil sites 504 6 412 s5) <;> rfl
    by_cases overflow : 2047 ≤ biased + carryAmount rounded
    · let inf := s5.write (r 17) 5
      have f436 : sites.find? (fun x => x.offset == 436) = some sites9[7] := rfl
      have a436 : scalarStep sites9[7] s5 = some (.offset 438, inf) := rfl
      have signed : inf.read (r 13) = signWord negative := signField
      obtain ⟨t, run, actual, flags, arg⟩ := infinity_linked inf negative signed
      refine ⟨13, before ++ [436,438,442,444,448,452], t, ?_, by decide, ?_, ?_, arg⟩
      · rw [toPack, if_pos overflow, runUntil_step (by decide) f436 a436, run]
        rfl
      · rwa [packedValue, if_neg sub, if_pos overflow]
      · rw [packedFlags, if_neg sub, if_pos overflow, flags]
        rfl
    · let payload := (coeff <<< (12 : Nat)) >>> (12 : Nat)
      let s6 := s5.write (r 5) (shiftResult .SLLI coeff 12)
      let s7 := s6.write (r 5) (shiftResult .SRLI (s6.read (r 5)) 12)
      let s8 := s7.write (r 14) (shiftResult .SLLI packedExponent 52)
      let s9 := s8.write (r 5) (registerResult .OR (s8.read (r 5)) (s8.read (r 14)))
      let t := s9.write (r 5) (registerResult .OR (s9.read (r 5)) (s9.read (r 13)))
      have f412 : sites.find? (fun x => x.offset == 412) = some sites8[13] := rfl
      have f414 : sites.find? (fun x => x.offset == 414) = some sites9[0] := rfl
      have f418 : sites.find? (fun x => x.offset == 418) = some sites9[1] := rfl
      have f420 : sites.find? (fun x => x.offset == 420) = some sites9[2] := rfl
      have f424 : sites.find? (fun x => x.offset == 424) = some sites9[3] := rfl
      have f448 : sites.find? (fun x => x.offset == 448) = some sites9[12] := rfl
      have f452 : sites.find? (fun x => x.offset == 452) = some sites9[13] := rfl
      have a412 : scalarStep sites8[13] s5 = some (.offset 414, s6) := rfl
      have a414 : scalarStep sites9[0] s6 = some (.offset 418, s7) := rfl
      have a418 : scalarStep sites9[1] s7 = some (.offset 420, s8) := rfl
      have a420 : scalarStep sites9[2] s8 = some (.offset 424, s9) := rfl
      have a424 : scalarStep sites9[3] s9 = some (.offset 448, s9) := rfl
      have a448 : scalarStep sites9[12] s9 = some (.offset 452, t) := rfl
      have a452 : scalarStep sites9[13] t = some (.offset 504, t) := rfl
      refine ⟨14, before ++ [412,414,418,420,424,448,452], t, ?_, by decide, ?_, ?_, rfl⟩
      · have expand :
            runUntil sites 504 14 386 s =
              (runUntil sites 504 7 412 s5).map (fun next => (before ++ next.1, next.2)) := by
          rw [runUntil_step (by decide) f386 a386, runUntil_step (by decide) f390 a390,
            if_neg (fun h => sub (minNormal.mp h)), runUntil_step (by decide) f394 a394,
            runUntil_step (by decide) f398 a398, runUntil_step (by decide) f400 a400,
            runUntil_step (by decide) f404 a404, runUntil_step (by decide) f408 a408, cond,
            if_neg (fun h => overflow (of_decide_eq_true h))]
          cases (runUntil sites 504 7 412 s5) <;> rfl
        rw [expand, runUntil_step (by decide) f412 a412, runUntil_step (by decide) f414 a414,
          runUntil_step (by decide) f418 a418, runUntil_step (by decide) f420 a420,
          runUntil_step (by decide) f424 a424, runUntil_step (by decide) f448 a448,
          runUntil_step (by decide) f452 a452, runUntil_done]
        rfl
      · change ((shiftResult .SRLI (shiftResult .SLLI coeff 12) 12 |||
          shiftResult .SLLI packedExponent 52) ||| s.read (r 13)) = _
        rw [packedValue, if_neg sub, if_neg overflow, signField, shift_immediate, shift_up, shift_up]
        change ((payload ||| (packedExponent <<< (52 : Nat))) ||| signWord negative) = _
        have payloadNat : payload.toNat = rounded / 2^carryAmount rounded % 2^52 := by
          exact (lower_fraction coeff).trans (congrArg (fun n => n % 2^52) coefNat)
        rw [← payloadNat, ← expNat]
        refine assemble negative _ _ (by omega) ?_
        rw [payloadNat]
        exact Nat.mod_lt _ (by decide)
      · rw [packedFlags, if_neg sub, if_neg overflow]
        rfl

end Libp2p.Decay.RISCV64
