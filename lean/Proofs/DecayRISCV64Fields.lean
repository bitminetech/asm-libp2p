import Proofs.DecayRISCV64Scalar
import Proofs.DecayRISCV64Numerics

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxRecDepth 4096 in
theorem fields_linked (s : ScalarState) :
    ∃ path t, runUntil sites 48 13 10 s = some (path, t) ∧ 546 ∉ path ∧
      t.read (r 13) = (if sign (s.read (r 5)) != sign (s.read (r 6)) then 0x8000000000000000 else 0) ∧
      (t.read (r 14)).toNat = exponent (s.read (r 5)) ∧
      (t.read (r 15)).toNat = exponent (s.read (r 6)) ∧
      (t.read (r 5)).toNat = fraction (s.read (r 5)) ∧
      (t.read (r 6)).toNat = fraction (s.read (r 6)) ∧
      t.read (r 12) = s.read (r 12) ∧ t.read (r 16) = 2047 ∧ t.read (r 17) = 0 := by
  let t1 := s.write (r 13) (registerResult .XOR (s.read (r 5)) (s.read (r 6)))
  let t2 := t1.write (r 13) (shiftResult .SRLI (t1.read (r 13)) 63)
  let t3 := t2.write (r 13) (shiftResult .SLLI (t2.read (r 13)) 63)
  let t4 := t3.write (r 14) (shiftResult .SLLI (t3.read (r 5)) 1)
  let t5 := t4.write (r 14) (shiftResult .SRLI (t4.read (r 14)) 53)
  let t6 := t5.write (r 15) (shiftResult .SLLI (t5.read (r 6)) 1)
  let t7 := t6.write (r 15) (shiftResult .SRLI (t6.read (r 15)) 53)
  let t8 := t7.write (r 5) (shiftResult .SLLI (t7.read (r 5)) 12)
  let t9 := t8.write (r 5) (shiftResult .SRLI (t8.read (r 5)) 12)
  let t10 := t9.write (r 6) (shiftResult .SLLI (t9.read (r 6)) 12)
  let t11 := t10.write (r 6) (shiftResult .SRLI (t10.read (r 6)) 12)
  let t12 := t11.write (r 16) (2047)
  let t13 := t12.write (r 17) (0)
  have found0 : sites.find? (fun atSite => atSite.offset == 10) = some sites0[3] := rfl
  have step0 : scalarStep sites0[3] s = some (.offset 14, t1) := rfl
  have found1 : sites.find? (fun atSite => atSite.offset == 14) = some sites0[4] := rfl
  have step1 : scalarStep sites0[4] t1 = some (.offset 16, t2) := rfl
  have found2 : sites.find? (fun atSite => atSite.offset == 16) = some sites0[5] := rfl
  have step2 : scalarStep sites0[5] t2 = some (.offset 18, t3) := rfl
  have found3 : sites.find? (fun atSite => atSite.offset == 18) = some sites0[6] := rfl
  have step3 : scalarStep sites0[6] t3 = some (.offset 22, t4) := rfl
  have found4 : sites.find? (fun atSite => atSite.offset == 22) = some sites0[7] := rfl
  have step4 : scalarStep sites0[7] t4 = some (.offset 24, t5) := rfl
  have found5 : sites.find? (fun atSite => atSite.offset == 24) = some sites0[8] := rfl
  have step5 : scalarStep sites0[8] t5 = some (.offset 28, t6) := rfl
  have found6 : sites.find? (fun atSite => atSite.offset == 28) = some sites0[9] := rfl
  have step6 : scalarStep sites0[9] t6 = some (.offset 30, t7) := rfl
  have found7 : sites.find? (fun atSite => atSite.offset == 30) = some sites0[10] := rfl
  have step7 : scalarStep sites0[10] t7 = some (.offset 32, t8) := rfl
  have found8 : sites.find? (fun atSite => atSite.offset == 32) = some sites0[11] := rfl
  have step8 : scalarStep sites0[11] t8 = some (.offset 36, t9) := rfl
  have found9 : sites.find? (fun atSite => atSite.offset == 36) = some sites0[12] := rfl
  have step9 : scalarStep sites0[12] t9 = some (.offset 38, t10) := rfl
  have found10 : sites.find? (fun atSite => atSite.offset == 38) = some sites0[13] := rfl
  have step10 : scalarStep sites0[13] t10 = some (.offset 42, t11) := rfl
  have found11 : sites.find? (fun atSite => atSite.offset == 42) = some sites1[0] := rfl
  have step11 : scalarStep sites1[0] t11 = some (.offset 46, t12) := rfl
  have found12 : sites.find? (fun atSite => atSite.offset == 46) = some sites1[1] := rfl
  have step12 : scalarStep sites1[1] t12 = some (.offset 48, t13) := rfl
  refine ⟨[10, 14, 16, 18, 22, 24, 28, 30, 32, 36, 38, 42, 46], t13, ?_, by decide, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩
  · rw [runUntil_step (by decide) found0 step0,
      runUntil_step (by decide) found1 step1,
      runUntil_step (by decide) found2 step2,
      runUntil_step (by decide) found3 step3,
      runUntil_step (by decide) found4 step4,
      runUntil_step (by decide) found5 step5,
      runUntil_step (by decide) found6 step6,
      runUntil_step (by decide) found7 step7,
      runUntil_step (by decide) found8 step8,
      runUntil_step (by decide) found9 step9,
      runUntil_step (by decide) found10 step10,
      runUntil_step (by decide) found11 step11,
      runUntil_step (by decide) found12 step12, runUntil_done]
    rfl
  · change (((s.read (r 5) ^^^ s.read (r 6)) >>> (63 : Nat)) <<< (63 : Nat)) = _
    exact sign_field _ _
  · change (((s.read (r 5) <<< (1 : Nat)) >>> (53 : Nat))).toNat = _
    exact exponent_field _
  · change (((s.read (r 6) <<< (1 : Nat)) >>> (53 : Nat))).toNat = _
    exact exponent_field _
  · change (((s.read (r 5) <<< (12 : Nat)) >>> (12 : Nat))).toNat = _
    exact fraction_field _
  · change (((s.read (r 6) <<< (12 : Nat)) >>> (12 : Nat))).toNat = _
    exact fraction_field _

end Libp2p.Decay.RISCV64
