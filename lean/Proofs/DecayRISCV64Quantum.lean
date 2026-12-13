import Proofs.DecayRISCV64Scan

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

private theorem signed_word (i : Int) (lo : -10000 ≤ i) (hi : i ≤ 10000) :
    (BitVec.ofInt 64 i).toInt = i :=
  BitVec.toInt_ofInt_eq_self (by decide) (by change -9223372036854775808 ≤ i; omega)
    (by change i < 9223372036854775808; omega)

private theorem sge (a b : Word) : branchTaken .BGE a b = decide (b.toInt ≤ a.toInt) := rfl

set_option maxRecDepth 4096 in
theorem quantum_linked (s : ScalarState) (inputPower : Int) (topBit : Nat)
    (powerLo : -2148 ≤ inputPower) (powerHi : inputPower ≤ 1944) (topBound : topBit ≤ 105)
    (r7 : s.read (r 7) = BitVec.ofInt 64 inputPower)
    (r30 : s.read (r 30) = BitVec.ofNat 64 topBit) :
    let quantum := max (-1074) (inputPower + Int.ofNat topBit - 52)
    ∃ path t, runUntil sites 222 7 198 s = some (path, t) ∧ 546 ∉ path ∧
      t.read (r 14) = BitVec.ofInt 64 (quantum + 1075) ∧
      t.read (r 30) = BitVec.ofInt 64 (quantum - inputPower) ∧
      t.read (r 7) = s.read (r 7) ∧ t.read (r 12) = s.read (r 12) ∧
      t.read (r 13) = s.read (r 13) ∧ t.read (r 17) = s.read (r 17) ∧
      t.read (r 28) = s.read (r 28) ∧ t.read (r 5) = s.read (r 5) := by
  let requested := inputPower + Int.ofNat topBit - 52
  let quantum := max (-1074) requested
  let s1 := s.write (r 30) (registerResult .ADD (s.read (r 30)) (s.read (r 7)))
  let s2 := s1.write (r 30) (immediateResult .ADDI (s1.read (r 30)) 4044)
  let s3 := s2.write (r 29) (immediateResult .ADDI 0 3022)
  have f198 : sites.find? (fun x => x.offset == 198) = some sites4[8] := rfl
  have f200 : sites.find? (fun x => x.offset == 200) = some sites4[9] := rfl
  have f204 : sites.find? (fun x => x.offset == 204) = some sites4[10] := rfl
  have f208 : sites.find? (fun x => x.offset == 208) = some sites4[11] := rfl
  have f212 : sites.find? (fun x => x.offset == 212) = some sites4[12] := rfl
  have f214 : sites.find? (fun x => x.offset == 214) = some sites4[13] := rfl
  have f218 : sites.find? (fun x => x.offset == 218) = some sites5[0] := rfl
  have a198 : scalarStep sites4[8] s = some (.offset 200, s1) := rfl
  have a200 : scalarStep sites4[9] s1 = some (.offset 204, s2) := rfl
  have a204 : scalarStep sites4[10] s2 = some (.offset 208, s3) := rfl
  have a208 : scalarStep sites4[11] s3 =
      some (.offset (if branchTaken .BGE (s3.read (r 30)) (s3.read (r 29)) then 214 else 212), s3) := rfl
  have got : s3.read (r 30) = BitVec.ofInt 64 requested := by
    change s.read (r 30) + s.read (r 7) + sign_extend (m := 64) (4044#12) = _
    have imm : sign_extend (m := 64) (4044#12) = BitVec.ofInt 64 (-52) := by decide +kernel
    rw [imm]
    rw [r30, r7, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 1
    change (topBit : Int) + inputPower + -52 = inputPower + (topBit : Int) - 52
    omega
  have minWord : s3.read (r 29) = BitVec.ofInt 64 (-1074) := by
    change immediateResult .ADDI 0 3022 = _
    decide +kernel
  have test : branchTaken .BGE (s3.read (r 30)) (s3.read (r 29)) = decide (-1074 ≤ requested) := by
    rw [sge, got, minWord, signed_word requested (by dsimp [requested]; omega) (by dsimp [requested]; omega),
      signed_word (-1074) (by decide) (by decide)]
  dsimp only
  rw [runUntil_step (by decide) f198 a198, runUntil_step (by decide) f200 a200,
    runUntil_step (by decide) f204 a204, runUntil_step (by decide) f208 a208, test]
  let stage := if -1074 ≤ requested then s3 else s3.write (r 30) (s3.read (r 29))
  have computed : stage.read (r 30) = BitVec.ofInt 64 quantum := by
    by_cases large : -1074 ≤ requested
    · rw [show stage = s3 from if_pos large, got, show quantum = requested from Int.max_eq_right large]
    · rw [show stage = s3.write (r 30) (s3.read (r 29)) from if_neg large,
        show quantum = -1074 from Int.max_eq_left (by omega)]
      have same (m : ScalarState) (w : Word) : (m.write (r 30) w).read (r 30) = w := rfl
      exact (same s3 (s3.read (r 29))).trans minWord
  have stagePreserves (i : BitVec 5) (different : i ≠ 30#5) : stage.read (r i) = s3.read (r i) := by
    by_cases large : -1074 ≤ requested
    · rw [show stage = s3 from if_pos large]
    · have eq : ((r 30) == (r i)) = false := by
        change ((30#5) == i) = false
        exact beq_eq_false_iff_ne.mpr (Ne.symm different)
      rw [show stage = s3.write (r 30) (s3.read (r 29)) from if_neg large]
      simp only [ScalarState.read, ScalarState.write, eq, Bool.false_eq_true, if_false]
  let s4 := stage.write (r 14) (immediateResult .ADDI (stage.read (r 30)) 1075)
  let t := s4.write (r 30) (registerResult .SUB (s4.read (r 30)) (s4.read (r 7)))
  have a214 : scalarStep sites4[13] stage = some (.offset 218, s4) := rfl
  have a218 : scalarStep sites5[0] s4 = some (.offset 222, t) := rfl
  have actual :
      (if -1074 ≤ requested then runUntil sites 222 3 214 s3 else runUntil sites 222 3 212 s3) =
        some ((if -1074 ≤ requested then [214,218] else [212,214,218]), t) := by
    by_cases large : -1074 ≤ requested
    · rw [if_pos large, if_pos large]
      have e214 : scalarStep sites4[13] s3 = some (.offset 218, s4) := by
        simpa only [stage, if_pos large] using a214
      rw [runUntil_step (by decide) f214 e214, runUntil_step (by decide) f218 a218, runUntil_done]
      rfl
    · rw [if_neg large, if_neg large]
      have a212 : scalarStep sites4[12] s3 = some (.offset 214, stage) := by
        rw [show stage = s3.write (r 30) (s3.read (r 29)) from if_neg large]
        change some (StepTarget.offset 214, s3.write (r 30) (0#64 + s3.read (r 29))) = _
        rw [BitVec.zero_add]
      rw [runUntil_step (by decide) f212 a212, runUntil_step (by decide) f214 a214,
        runUntil_step (by decide) f218 a218, runUntil_done]
      rfl
  refine ⟨[198,200,204,208] ++ (if -1074 ≤ requested then [214,218] else [212,214,218]), t, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases large : -1074 ≤ requested
    · rw [if_pos (decide_eq_true large), if_pos large]
      rw [if_pos large, if_pos large] at actual
      rw [actual]
      rfl
    · rw [if_neg (fun h => large (of_decide_eq_true h)), if_neg large]
      rw [if_neg large, if_neg large] at actual
      rw [actual]
      rfl
  · split <;> decide
  · change stage.read (r 30) + BitVec.ofInt 64 1075 = _
    rw [computed, BitVec.ofInt_add]
  · change stage.read (r 30) - stage.read (r 7) = _
    rw [computed, stagePreserves 7 (by decide), show s3.read (r 7) = s.read (r 7) from rfl, r7,
      BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl
  · exact stagePreserves 7 (by decide)
  · exact stagePreserves 12 (by decide)
  · exact stagePreserves 13 (by decide)
  · exact stagePreserves 17 (by decide)
  · exact stagePreserves 28 (by decide)
  · exact stagePreserves 5 (by decide)

end Libp2p.Decay.RISCV64
