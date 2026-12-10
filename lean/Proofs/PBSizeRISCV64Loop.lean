import Proofs.PBSizeRISCV64Closed
import Proofs.PBSize

namespace Libp2p.PBSize.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength (lengthAux lengthAux_pos)
open Libp2p.VarintLength.RISCV64 (aligned_offset execute_back)

theorem loopPath_length (first : Bool) (n : Nat) : (loopPath first n).length = 4*n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loopPath, List.replicate_succ, Nat.mul_add] at *; omega

def LoopFrame (s t : Machine) (first : Bool) : Prop :=
  t.mem = s.mem ∧ ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ cursorReg first → r ≠ .x28 →
    t.regs.get? r = s.regs.get? r

theorem LoopFrame.trans {s t u : Machine} {first : Bool}
    (st : LoopFrame s t first) (tu : LoopFrame t u first) : LoopFrame s u first :=
  ⟨tu.1.trans st.1, fun r h1 h2 h3 h4 => (tu.2 r h1 h2 h3 h4).trans (st.2 r h1 h2 h3 h4)⟩

theorem loop_test {p : Placement} {initial s : Machine} {base f l o stop : Address} (first : Bool)
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s)
    (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base (loopSite first 0)))
    (word : Address) (known : cursorWord s first = some word)
    (threshold : s.regs.get? .x29 = some 128#64) :
    let i := loopSite first 0
    let j := if word.toNat < 128 then exitSite first else loopSite first 1
    ∃ final, ClosedStep p base f l o i s final ∧ final.regs.get? .PC = some (sitePC base j) ∧
      Stable p initial final ∧ final.mem = s.mem ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → final.regs.get? r = s.regs.get? r := by
  let i := loopSite first 0
  let target := sitePC base (exitSite first)
  have dest : sitePC base i + 12#64 = target := by
    cases first <;> simp [i, target, sitePC, siteAt, sites, loopSite, exitSite, BitVec.add_assoc] <;> rfl
  have targetEven : Sail.BitVec.access target 0 = 0#1 :=
    aligned_offset base b.even (siteAt (exitSite first)).offset (by cases first <;> decide)
  have handler (writes : Writes) (safe : ∀ w ∈ writes, PeerSafe p base f l o w.1) :
      let u := prepared base i (applyPeerWrites s writes)
      (executeScalar (siteAt i).scalar).run u =
        .ok (.Retire_Success ()) (if word.toNat < 128 then put u .nextPC target else u) := by
    let u := prepared base i (applyPeerWrites s writes)
    have stillStable := stable_peers stable writes (fun w h => (safe w h).1)
    have profile := b.profile u (stillStable.put .nextPC (sequentialTarget base i) rfl)
    have atPC := at_prepared pc
    have word' : cursorWord (prepared base i s) first = some word := by
      cases first
      · change (prepared base i s).regs.get? .x7 = some word
        rw [prepared, read_put_other _ _ _ _ (by decide)]
        exact known
      · change (prepared base i s).regs.get? .x5 = some word
        rw [prepared, read_put_other _ _ _ _ (by decide)]
        exact known
    have threshold' : (prepared base i s).regs.get? .x29 = some 128#64 := by
      rw [prepared, read_put_other _ _ _ _ (by decide)]
      exact threshold
    have regs := peers_prepared_regs base i s writes
    have effect := execute_loop_test u first (sitePC base i) word
      (by simpa only [u, regs] using atPC)
      ((cursorWord_congr first regs).trans word')
      (by simpa only [u, regs] using threshold') (dest ▸ targetEven) ⟨profile.1, profile.2⟩
    rw [dest] at effect
    cases first <;> exact effect
  have ordinary : NoAccess i := by cases first <;> decide
  dsimp only
  by_cases done : word.toNat < 128
  · rw [if_pos done]
    have retired := closed_jump b stable loaded i ordinary pc target (fun w h => by
      simpa only [if_pos done] using handler w h)
    refine ⟨jumpAdvanced base i s target, retired, read_put _ _ _,
      stable_branch stable base i target, rfl, ?_⟩
    intro r h1 h2
    simp only [jumpAdvanced, prepared, read_put_other _ _ _ _ h1, read_put_other _ _ _ _ h2]
  · rw [if_neg done]
    have retired := closed_fallthrough b stable loaded i ordinary pc (fun w h => by
      simpa only [if_neg done] using handler w h)
    refine ⟨fallthrough base i s, retired, ?_,
      stable_fallthrough stable base i, rfl, ?_⟩
    · rw [← advance_pc base i (loopSite first 1) (by cases first <;> decide)]
      exact read_put _ _ _
    · intro r h1 h2
      simp only [fallthrough, prepared, read_put_other _ _ _ _ h1, read_put_other _ _ _ _ h2]

theorem loop_iteration {p : Placement} {initial s : Machine} {base f l o stop : Address} (first : Bool)
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s) (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base (loopSite first 0)))
    (word count : Address) (wordHere : cursorWord s first = some word)
    (countHere : s.regs.get? .x28 = some count) (threshold : s.regs.get? .x29 = some 128#64)
    (more : 128 ≤ word.toNat) :
    ∃ final, ClosedRun p base f l o [loopSite first 0, loopSite first 1, loopSite first 2, loopSite first 3] s final ∧
      final.regs.get? .PC = some (sitePC base (loopSite first 0)) ∧ Stable p initial final ∧
      LoopFrame s final first ∧ cursorWord final first = some (word >>> 7) ∧
      final.regs.get? .x28 = some (count + 1) := by
  obtain ⟨a, test, pa, sa, ma, ra⟩ := loop_test first b stable loaded pc word wordHere threshold
  have more' := Nat.not_lt.mpr more
  simp only [if_neg more'] at pa
  let i := loopSite first 1
  let j := loopSite first 2
  let k := loopSite first 3
  let afterShift := if first then writeAdvanced base i a .x5 (word >>> 7)
    else writeAdvanced base i a .x7 (word >>> 7)
  have rawWord : cursorWord (prepared base i a) first = some word := by
    cases first
    · change (prepared base i a).regs.get? .x7 = some word
      rw [prepared, read_put_other _ _ _ _ (by decide), ra .x7 (by decide) (by decide)]
      exact wordHere
    · change (prepared base i a).regs.get? .x5 = some word
      rw [prepared, read_put_other _ _ _ _ (by decide), ra .x5 (by decide) (by decide)]
      exact wordHere
  have shift : ClosedStep p base f l o i a afterShift := by
    cases first
    · apply closed_write_reg b sa (MemStable.image ma loaded) i pa .x7 _ (by decide) (by decide)
      intro u same
      exact execute_reduce u false word ((cursorWord_congr false same).trans rawWord)
    · apply closed_write_reg b sa (MemStable.image ma loaded) i pa .x5 _ (by decide) (by decide)
      intro u same
      exact execute_reduce u true word ((cursorWord_congr true same).trans rawWord)
  have stableShift : Stable p initial afterShift := by
    cases first
    · exact stable_write sa base i .x7 (word >>> 7) rfl
    · exact stable_write sa base i .x5 (word >>> 7) rfl
  have shiftMem : afterShift.mem = s.mem := by cases first <;> exact ma
  have pcShift : afterShift.regs.get? .PC = some (sitePC base j) := by
    rw [← advance_pc base i j (by cases first <;> decide)]
    cases first <;> exact read_put _ _ _
  have countShift : (prepared base j afterShift).regs.get? .x28 = some count := by
    cases first <;> simp (disch := decide) only [Bool.false_eq_true, if_false, if_true,
      prepared, afterShift, writeAdvanced, read_put_other, ra .x28 (by decide) (by decide), countHere]
  let afterCount := writeAdvanced base j afterShift .x28 (count + 1)
  have counted : ClosedStep p base f l o j afterShift afterCount := by
    apply closed_write_reg b stableShift (MemStable.image shiftMem loaded) j pcShift .x28 _ (by decide)
      (by cases first <;> decide)
    intro u same
    have effect := execute_count u count (by rwa [same])
    cases first <;> exact effect
  have stableCount := stable_write stableShift base j .x28 (count + 1) (by decide)
  have pcCount : afterCount.regs.get? .PC = some (sitePC base k) := by
    rw [← advance_pc base j k (by cases first <;> decide)]
    exact read_put _ _ _
  let target := sitePC base (loopSite first 0)
  have backTarget : sitePC base k - 10#64 = target := by
    cases first
    · change base + 44#64 - 10#64 = base + 34#64
      bv_omega
    · change base + 32#64 - 10#64 = base + 22#64
      bv_omega
  have even : Sail.BitVec.access target 0 = 0#1 :=
    aligned_offset base b.even (siteAt (loopSite first 0)).offset (by cases first <;> decide)
  have loop : ClosedStep p base f l o k afterCount (jumpAdvanced base k afterCount target) := by
    apply closed_jump b stableCount (MemStable.image shiftMem loaded) k (by cases first <;> decide) pcCount target
    intro writes safe
    let peer := applyPeerWrites afterCount writes
    let u := prepared base k peer
    have stablePeer := stable_peers stableCount writes (fun w h => (safe w h).1)
    have profile := b.profile u (stablePeer.put .nextPC (sequentialTarget base k) rfl)
    have atPC : peer.regs.get? .PC = some (sitePC base k) := by simpa only [peer, peers_regs] using pcCount
    have effect := execute_back u (sitePC base k) (sequentialTarget base k)
      (at_prepared atPC) (read_put _ _ _) (backTarget ▸ even) ⟨profile.1, profile.2⟩
    rw [backTarget] at effect
    cases first <;> exact effect
  refine ⟨_, .next test (.next shift (.next counted (.next loop (.refl _)))), read_put _ _ _,
    stable_branch stableCount base k target, ⟨shiftMem, ?_⟩, ?_, ?_⟩
  · intro reg hp hn hr hc
    cases first
    · have hr' : reg ≠ .x7 := hr
      simpa (disch := assumption) only [jumpAdvanced, afterCount, afterShift, Bool.false_eq_true,
        if_false, writeAdvanced, prepared, read_put_other] using ra reg hp hn
    · have hr' : reg ≠ .x5 := hr
      simpa (disch := assumption) only [jumpAdvanced, afterCount, afterShift, if_true,
        writeAdvanced, prepared, read_put_other] using ra reg hp hn
  · cases first <;> simp (disch := decide) only [cursorWord, jumpAdvanced, afterCount,
      afterShift, Bool.false_eq_true, if_false, if_true, writeAdvanced, prepared, read_put_other, read_put]
  · cases first <;> simp (disch := decide) only [jumpAdvanced, afterCount,
      afterShift, Bool.false_eq_true, if_false, if_true, writeAdvanced, prepared, read_put_other, read_put]

theorem run_loop {p : Placement} {initial s : Machine} {base f l o stop : Address} (first : Bool)
    (b : Boundary p initial base f l o stop) (stable : Stable p initial s) (loaded : ImageMapped (p.view s) base)
    (pc : s.regs.get? .PC = some (sitePC base (loopSite first 0)))
    (word count : Address) (wordHere : cursorWord s first = some word)
    (countHere : s.regs.get? .x28 = some count) (threshold : s.regs.get? .x29 = some 128#64)
    (fuel : Nat) (positive : 0 < fuel) (bound : word.toNat < 128^fuel) :
    ∃ final, ClosedRun p base f l o (loopPath first (lengthAux word.toNat fuel - 1)) s final ∧
      final.regs.get? .PC = some (sitePC base (exitSite first)) ∧ Stable p initial final ∧
      LoopFrame s final first ∧
      final.regs.get? .x28 = some (count + BitVec.ofNat 64 (lengthAux word.toNat fuel - 1)) := by
  induction fuel generalizing s word count with
  | zero => omega
  | succ fuel ih =>
    by_cases done : word.toNat < 128
    · obtain ⟨final, step, target, stable', mem, frame⟩ :=
        loop_test first b stable loaded pc word wordHere threshold
      refine ⟨final, ?_, by simpa [done] using target, stable', ⟨mem, fun r hp hn _ _ => frame r hp hn⟩, ?_⟩
      · simpa [lengthAux, done, loopPath] using ClosedRun.next step (ClosedRun.refl _)
      · simpa [lengthAux, done, frame .x28 (by decide) (by decide)] using countHere
    · obtain ⟨next, step, pcNext, stableNext, frame, wordNext, countNext⟩ :=
        loop_iteration first b stable loaded pc word count wordHere countHere threshold (Nat.le_of_not_lt done)
      have thresholdNext : next.regs.get? .x29 = some 128#64 := by
        rw [frame.2 _ (by decide) (by decide) (by cases first <;> decide) (by decide)]
        exact threshold
      have reduced : (word >>> 7).toNat = word.toNat / 128 := by
        simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have active : 0 < fuel := by cases fuel <;> simp_all <;> omega
      have smaller : (word >>> 7).toNat < 128^fuel := by
        rw [reduced]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).2 (by simpa [Nat.pow_succ] using bound)
      obtain ⟨final, rest, returned, stableFinal, finalFrame, finalCount⟩ :=
        ih stableNext (MemStable.image frame.1 loaded) pcNext (word >>> 7) (count + 1)
          wordNext countNext thresholdNext active smaller
      have nonzero := lengthAux_pos fuel (word.toNat / 128) active
      have countEq : lengthAux word.toNat (fuel + 1) - 1 =
          (lengthAux (word >>> 7).toNat fuel - 1) + 1 := by
        rw [lengthAux, if_neg done, reduced]
        omega
      refine ⟨final, ?_, returned, stableFinal, frame.trans finalFrame, ?_⟩
      · rw [countEq]
        simpa [loopPath, List.replicate_succ, List.append_assoc] using step.trans rest
      · rw [countEq, BitVec.ofNat_add, finalCount]
        congr 1
        bv_omega

end Libp2p.PBSize.RISCV64
