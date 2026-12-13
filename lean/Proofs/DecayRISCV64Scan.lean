import Proofs.DecayRISCV64Segments
import Proofs.DecayRISCV64Numerics

namespace Libp2p.Decay.RISCV64

open LeanRV64D LeanRV64D.Functions

private abbrev r : BitVec 5 → regidx := .Regidx

private def probe (distance : BitVec 6) (s : ScalarState) : ScalarState :=
  let upper := shiftResult .SRLI (s.read (r 29)) distance
  let scanned := s.write (r 31) upper
  if upper = 0 then scanned
  else (scanned.write (r 29) upper).write (r 30) (s.read (r 30) + distance.setWidth 64)

private theorem scan_block {a b c d e : Nat} {sa sb sc sd : Site} (k : BitVec 6)
    (fa : sites.find? (fun x => x.offset == a) = some sa)
    (fb : sites.find? (fun x => x.offset == b) = some sb)
    (fc : sites.find? (fun x => x.offset == c) = some sc)
    (fd : sites.find? (fun x => x.offset == d) = some sd)
    (neqA : a ≠ e) (neqB : b ≠ e) (neqC : c ≠ e) (neqD : d ≠ e)
    (decodeA : sa.scalar = .SHIFTIOP (k, r 29, r 31, .SRLI))
    (decodeB : sb.scalar = .BTYPE (BitVec.ofInt 13 (Int.ofNat e - Int.ofNat b), r 0, r 31, .BEQ))
    (decodeC : sc.scalar = .RTYPE (r 31, r 0, r 29, .ADD))
    (decodeD : sd.scalar = .ITYPE (k.setWidth 12, r 30, r 30, .ADDI))
    (nextA : sa.offset + sa.encoding.width = b)
    (nextB : sb.offset + sb.encoding.width = c)
    (nextC : sc.offset + sc.encoding.width = d)
    (nextD : sd.offset + sd.encoding.width = e)
    (branch : (Int.ofNat sb.offset + (BitVec.ofInt 13 (Int.ofNat e - Int.ofNat b)).toInt).toNat = e)
    (s : ScalarState) :
    runUntil sites e 4 a s =
      some ((if shiftResult .SRLI (s.read (r 29)) k = 0 then [sa.offset, sb.offset]
        else [sa.offset, sb.offset, sc.offset, sd.offset]), probe k s) := by
  let upper := shiftResult .SRLI (s.read (r 29)) k
  let scanned := s.write (r 31) upper
  let afterMove := scanned.write (r 29) upper
  have opA : scalarStep sa s = some (.offset b, scanned) := by
    simp only [scalarStep, decodeA, nextA, scanned, upper]
  have opB : scalarStep sb scanned = some (.offset (if upper = 0 then e else c), scanned) := by
    have readTop : scanned.read (r 31) = upper := rfl
    have readZero : scanned.read (r 0) = 0 := rfl
    simp only [scalarStep, decodeB, readTop, readZero, branchTaken, beq_iff_eq, branch, nextB]
  have opC : scalarStep sc scanned = some (.offset d, afterMove) := by
    simp only [scalarStep, decodeC, nextC, registerResult, afterMove]
    change some (StepTarget.offset d, scanned.write (r 29) (0#64 + upper)) = _
    rw [BitVec.zero_add]
  have same : sign_extend (m := 64) (k.setWidth 12) = k.setWidth 64 := by
    change (k.setWidth 12).signExtend 64 = k.setWidth 64
    bv_decide
  have opD : scalarStep sd afterMove =
      some (.offset e, afterMove.write (r 30) (s.read (r 30) + k.setWidth 64)) := by
    have preserves : afterMove.read (r 30) = s.read (r 30) := rfl
    simp only [scalarStep, decodeD, nextD, immediateResult, same, preserves]
  rw [runUntil_step neqA fa opA, runUntil_step neqB fb opB]
  change _ = some ((if upper = 0 then _ else _), probe k s)
  by_cases zero : upper = 0
  · rw [if_pos zero, if_pos zero, runUntil_done]
    unfold probe
    change some ([sa.offset, sb.offset], scanned) = some (_, if upper = 0 then scanned else _)
    rw [if_pos zero]
  · rw [if_neg zero, if_neg zero, runUntil_step neqC fc opC, runUntil_step neqD fd opD, runUntil_done]
    unfold probe
    change some ([sa.offset, sb.offset, sc.offset, sd.offset], _) = some (_, if upper = 0 then scanned else _)
    rw [if_neg zero]

private def probes (s : ScalarState) : ScalarState :=
  probe 1 (probe 2 (probe 4 (probe 8 (probe 16 (probe 32 s)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem sequence_linked (s : ScalarState) :
    ∃ fuel path, runUntil sites 198 fuel 124 s = some (path, probes s) ∧ 546 ∉ path := by
  let s1 := probe 32 s
  let path1 := if shiftResult .SRLI (s.read (r 29)) 32 = 0 then [124, 128] else [124, 128, 132, 134]
  have stage1 : runUntil sites 138 4 124 s = some (path1, s1) :=
    scan_block (sa := sites2[12]) (sb := sites2[13])
      (sc := sites3[0]) (sd := sites3[1]) (e := 138) 32
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl s
  have safe1 : 198 ∉ path1 := by unfold path1; split <;> decide
  let s2 := probe 16 s1
  let path2 := if shiftResult .SRLI (s1.read (r 29)) 16 = 0 then [138, 142] else [138, 142, 146, 148]
  have stage2 : runUntil sites 150 4 138 s1 = some (path2, s2) :=
    scan_block (sa := sites3[2]) (sb := sites3[3])
      (sc := sites3[4]) (sd := sites3[5]) (e := 150) 16
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl s1
  have safe2 : 198 ∉ path2 := by unfold path2; split <;> decide
  let s3 := probe 8 s2
  let path3 := if shiftResult .SRLI (s2.read (r 29)) 8 = 0 then [150, 154] else [150, 154, 158, 160]
  have stage3 : runUntil sites 162 4 150 s2 = some (path3, s3) :=
    scan_block (sa := sites3[6]) (sb := sites3[7])
      (sc := sites3[8]) (sd := sites3[9]) (e := 162) 8
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl s2
  have safe3 : 198 ∉ path3 := by unfold path3; split <;> decide
  let s4 := probe 4 s3
  let path4 := if shiftResult .SRLI (s3.read (r 29)) 4 = 0 then [162, 166] else [162, 166, 170, 172]
  have stage4 : runUntil sites 174 4 162 s3 = some (path4, s4) :=
    scan_block (sa := sites3[10]) (sb := sites3[11])
      (sc := sites3[12]) (sd := sites3[13]) (e := 174) 4
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl s3
  have safe4 : 198 ∉ path4 := by unfold path4; split <;> decide
  let s5 := probe 2 s4
  let path5 := if shiftResult .SRLI (s4.read (r 29)) 2 = 0 then [174, 178] else [174, 178, 182, 184]
  have stage5 : runUntil sites 186 4 174 s4 = some (path5, s5) :=
    scan_block (sa := sites4[0]) (sb := sites4[1])
      (sc := sites4[2]) (sd := sites4[3]) (e := 186) 2
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl s4
  have safe5 : 198 ∉ path5 := by unfold path5; split <;> decide
  let s6 := probe 1 s5
  let path6 := if shiftResult .SRLI (s5.read (r 29)) 1 = 0 then [186, 190] else [186, 190, 194, 196]
  have stage6 : runUntil sites 198 4 186 s5 = some (path6, s6) :=
    scan_block (sa := sites4[4]) (sb := sites4[5])
      (sc := sites4[6]) (sd := sites4[7]) (e := 198) 1
      rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl s5
  refine ⟨path1.length + (path2.length + (path3.length + (path4.length + (path5.length + 4)))),
    path1 ++ path2 ++ path3 ++ path4 ++ path5 ++ path6, ?_, ?_⟩
  · rw [runUntil_continue stage1 safe1, runUntil_continue stage2 safe2, runUntil_continue stage3 safe3,
      runUntil_continue stage4 safe4, runUntil_continue stage5 safe5, stage6]
    simp only [Option.map_some, List.append_assoc]
    rfl
  · simp only [List.mem_append, not_or]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · unfold path1; split <;> decide
    · unfold path2; split <;> decide
    · unfold path3; split <;> decide
    · unfold path4; split <;> decide
    · unfold path5; split <;> decide
    · unfold path6; split <;> decide

private def projected (s : ScalarState) : Nat × Nat :=
  ((s.read (r 29)).toNat, (s.read (r 30)).toNat)

private theorem probe_projected (s : ScalarState) (k : BitVec 6)
    (fits : (s.read (r 30)).toNat + k.toNat < 2^64) :
    projected (probe k s) = logProbe k.toNat (projected s) ∧
      (projected (probe k s)).2 ≤ (projected s).2 + k.toNat := by
  let upper := shiftResult .SRLI (s.read (r 29)) k
  let scanned := s.write (r 31) upper
  have shift : upper = s.read (r 29) >>> k.toNat := by
    have packed : Sail.BitVec.extractLsb k 5 0 = k := by
      change k.extractLsb' 0 6 = k
      exact BitVec.extractLsb'_eq_self
    change shiftResult .SRLI (s.read (r 29)) k = _
    unfold shiftResult
    rw [show (LeanRV64D.Functions.log2_xlen - 1 : Int).toNat = 5 from rfl, packed]
    rfl
  have shifted : upper.toNat = (projected s).1 >>> k.toNat := by
    rw [shift, BitVec.toNat_ushiftRight]
    rfl
  by_cases zero : upper = 0
  · have dropZero : (projected s).1 >>> k.toNat = 0 := shifted.symm.trans (congrArg BitVec.toNat zero)
    have same : projected scanned = projected s := rfl
    change projected (if upper = 0 then scanned else _) = _ ∧
      (projected (if upper = 0 then scanned else _)).2 ≤ _
    rw [if_pos zero, same]
    unfold logProbe
    rw [if_pos dropZero]
    exact ⟨rfl, Nat.le_add_right _ _⟩
  · have dropNonzero : (projected s).1 >>> k.toNat ≠ 0 := by
      intro bad
      exact zero (BitVec.eq_of_toNat_eq (shifted.trans bad))
    have sum : (s.read (r 30) + k.setWidth 64).toNat = (s.read (r 30)).toNat + k.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_setWidth]
      have small : k.toNat < 2^64 := by have h := k.isLt; omega
      rw [Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fits]
    change projected (if upper = 0 then scanned else _) = _ ∧
      (projected (if upper = 0 then scanned else _)).2 ≤ _
    rw [if_neg zero]
    unfold logProbe
    rw [if_neg dropNonzero]
    change (upper.toNat, (s.read (r 30) + k.setWidth 64).toNat) = _ ∧
      (s.read (r 30) + k.setWidth 64).toNat ≤ _
    rw [shifted, sum]
    exact ⟨rfl, Nat.le_refl _⟩

private theorem probe_commutes (s : ScalarState) (k : BitVec 6) (i : BitVec 5)
    (a : i ≠ 29#5) (b : i ≠ 30#5) (c : i ≠ 31#5) :
    (probe k s).read (r i) = s.read (r i) := by
  have oa : (r 29 == r i) = false := (show ((29#5) == i) = false from beq_eq_false_iff_ne.mpr (Ne.symm a))
  have ob : (r 30 == r i) = false := (show ((30#5) == i) = false from beq_eq_false_iff_ne.mpr (Ne.symm b))
  have oc : (r 31 == r i) = false := (show ((31#5) == i) = false from beq_eq_false_iff_ne.mpr (Ne.symm c))
  unfold probe
  dsimp only
  split <;> simp only [ScalarState.read, ScalarState.write, oa, ob, oc, Bool.false_eq_true, if_false]

theorem scan_linked (s : ScalarState) (half : s.read (r 29) ≠ 0)
    (small : (s.read (r 30)).toNat ≤ 64) :
    ∃ fuel path t, runUntil sites 198 fuel 124 s = some (path, t) ∧ 546 ∉ path ∧
      (∀ i, i ≠ 29#5 → i ≠ 30#5 → i ≠ 31#5 → t.read (r i) = s.read (r i)) ∧
      (t.read (r 29)).toNat = 1 ∧
      (t.read (r 30)).toNat = (s.read (r 29)).toNat.log2 + (s.read (r 30)).toNat := by
  let s1 := probe 32 s
  let s2 := probe 16 s1
  let s3 := probe 8 s2
  let s4 := probe 4 s3
  let s5 := probe 2 s4
  have b0 : (projected s).2 ≤ 64 := small
  have h1 := probe_projected s 32 (by change (projected s).2 + 32 < 2^64; omega)
  have b1 : (projected s1).2 ≤ 96 := by
    have h : (projected s1).2 ≤ (projected s).2 + 32 := h1.2
    omega
  have h2 := probe_projected s1 16 (by change (projected s1).2 + 16 < 2^64; omega)
  have b2 : (projected s2).2 ≤ 112 := by
    have h : (projected s2).2 ≤ (projected s1).2 + 16 := h2.2
    omega
  have h3 := probe_projected s2 8 (by change (projected s2).2 + 8 < 2^64; omega)
  have b3 : (projected s3).2 ≤ 120 := by
    have h : (projected s3).2 ≤ (projected s2).2 + 8 := h3.2
    omega
  have h4 := probe_projected s3 4 (by change (projected s3).2 + 4 < 2^64; omega)
  have b4 : (projected s4).2 ≤ 124 := by
    have h : (projected s4).2 ≤ (projected s3).2 + 4 := h4.2
    omega
  have h5 := probe_projected s4 2 (by change (projected s4).2 + 2 < 2^64; omega)
  have b5 : (projected s5).2 ≤ 126 := by
    have h : (projected s5).2 ≤ (projected s4).2 + 2 := h5.2
    omega
  have h6 := probe_projected s5 1 (by change (projected s5).2 + 1 < 2^64; omega)
  have result : projected (probes s) =
      logProbe 1 (logProbe 2 (logProbe 4 (logProbe 8 (logProbe 16 (logProbe 32 (projected s)))))) := by
    change projected (probe 1 s5) = _
    rw [h6.1, show projected s5 = _ from h5.1, show projected s4 = _ from h4.1,
      show projected s3 = _ from h3.1, show projected s2 = _ from h2.1, show projected s1 = _ from h1.1]
    rfl
  obtain ⟨fuel, path, run, safe⟩ := sequence_linked s
  refine ⟨fuel, path, probes s, run, safe, ?_, ?_⟩
  · intro i a b c
    unfold probes
    rw [probe_commutes _ _ _ a b c, probe_commutes _ _ _ a b c, probe_commutes _ _ _ a b c,
      probe_commutes _ _ _ a b c, probe_commutes _ _ _ a b c, probe_commutes _ _ _ a b c]
  · change (projected (probes s)).1 = 1 ∧ (projected (probes s)).2 = _
    rw [result]
    exact scanBitLength _ _ half

set_option maxRecDepth 4096 in
theorem scan_select_highest (s : ScalarState) (nonzero : s.read (r 28) ≠ 0 ∨ s.read (r 5) ≠ 0) :
    ∃ path t, runUntil sites 124 5 110 s = some (path, t) ∧ 546 ∉ path ∧
      (∀ i, i ≠ 29#5 → i ≠ 30#5 → t.read (r i) = s.read (r i)) ∧
      t.read (r 29) ≠ 0 ∧ (t.read (r 30)).toNat ≤ 64 ∧
      (t.read (r 29)).toNat.log2 + (t.read (r 30)).toNat =
        ((s.read (r 28)).toNat * 2^64 + (s.read (r 5)).toNat).log2 := by
  let s1 := s.write (r 29) (s.read (r 28))
  let s2 := s1.write (r 30) 64
  have found110 : sites.find? (fun x => x.offset == 110) = some sites2[7] := rfl
  have found112 : sites.find? (fun x => x.offset == 112) = some sites2[8] := rfl
  have found116 : sites.find? (fun x => x.offset == 116) = some sites2[9] := rfl
  have found120 : sites.find? (fun x => x.offset == 120) = some sites2[10] := rfl
  have found122 : sites.find? (fun x => x.offset == 122) = some sites2[11] := rfl
  have step110 : scalarStep sites2[7] s = some (.offset 112, s1) := by
    change some (StepTarget.offset 112, s.write (r 29) (0#64 + s.read (r 28))) = _
    rw [BitVec.zero_add]
  have step112 : scalarStep sites2[8] s1 = some (.offset 116, s2) := rfl
  have step116 : scalarStep sites2[9] s2 =
      some (.offset (if branchTaken .BNE (s.read (r 28)) 0 then 124 else 120), s2) := rfl
  rw [runUntil_step (by decide) found110 step110, runUntil_step (by decide) found112 step112,
    runUntil_step (by decide) found116 step116]
  by_cases highZero : s.read (r 28) = 0
  · have lowNonzero : s.read (r 5) ≠ 0 := nonzero.resolve_left (not_not_intro highZero)
    have skip : ¬branchTaken .BNE (s.read (r 28)) 0 = true := by rw [highZero]; decide
    let s3 := s2.write (r 29) (s.read (r 5))
    let t := s3.write (r 30) 0
    have step120 : scalarStep sites2[10] s2 = some (.offset 122, s3) := by
      change some (StepTarget.offset 122, s2.write (r 29) (0#64 + s.read (r 5))) = _
      rw [BitVec.zero_add]
    have step122 : scalarStep sites2[11] s3 = some (.offset 124, t) := rfl
    rw [if_neg skip, runUntil_step (by decide) found120 step120,
      runUntil_step (by decide) found122 step122, runUntil_done]
    refine ⟨[110,112,116,120,122], t, rfl, by decide, ?_, lowNonzero, by change 0 ≤ 64; decide, ?_⟩
    · exact fun i a b => by
        have oa : (r 29 == r i) = false := (show ((29#5) == i) = false from beq_eq_false_iff_ne.mpr (Ne.symm a))
        have ob : (r 30 == r i) = false := (show ((30#5) == i) = false from beq_eq_false_iff_ne.mpr (Ne.symm b))
        simp only [t, s3, s2, s1, ScalarState.read, ScalarState.write, oa, ob, Bool.false_eq_true, if_false]
    change (s.read (r 5)).toNat.log2 + 0 = _
    have zeroNat : (s.read (r 28)).toNat = 0 := congrArg BitVec.toNat highZero
    simp only [zeroNat, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  · have falls : branchTaken .BNE (s.read (r 28)) 0 = true := bne_iff_ne.mpr highZero
    rw [if_pos falls, runUntil_done]
    refine ⟨[110,112,116], s2, rfl, by decide, ?_, highZero, by change 64 ≤ 64; decide, ?_⟩
    · exact fun i a b => by
        have oa : (r 29 == r i) = false := (show ((29#5) == i) = false from beq_eq_false_iff_ne.mpr (Ne.symm a))
        have ob : (r 30 == r i) = false := (show ((30#5) == i) = false from beq_eq_false_iff_ne.mpr (Ne.symm b))
        simp only [s2, s1, ScalarState.read, ScalarState.write, oa, ob, Bool.false_eq_true, if_false]
    let coefficient := (s.read (r 28)).toNat * 2^64 + (s.read (r 5)).toNat
    have quotient : coefficient / 2^64 = (s.read (r 28)).toNat := by
      have lo := (s.read (r 5)).isLt
      change ((s.read (r 28)).toNat * 2^64 + (s.read (r 5)).toNat) / 2^64 = _
      omega
    have positive : 0 < coefficient / 2^64 := by
      rw [quotient]
      apply Nat.pos_of_ne_zero
      intro h
      exact highZero (BitVec.eq_of_toNat_eq h)
    change _ + 64 = coefficient.log2
    rw [log2_drop coefficient 64 positive, quotient]
    rfl

end Libp2p.Decay.RISCV64
