import Proofs.SeenDeliveredRISCV64Return
import Models.SeenDelivered

namespace Libp2p.SeenDelivered.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (aligned_offset patchWord)

private theorem countNZ {n : Nat} (fit : n + 1 < 2^64) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro zero
  have natural := congrArg BitVec.toNat zero
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at natural
  omega

set_option maxHeartbeats 8000000 in
set_option linter.unusedSimpArgs false in
theorem scan {p : Placement} {s : Machine} {base table query output stop key : Address}
    {count : Nat} (entry : Boundary p s base table query output stop count)
    (t : Machine) (index : Nat) (slots : List (BitVec 16))
    (bounded : index + slots.length = count)
    (records : tableAt p s table index slots)
    (stable : Stable p s t) (same : t.mem = s.mem)
    (pc : t.regs.get? .PC = some (sitePC base 2))
    (cursor : t.regs.get? .x11 = some (table + BitVec.ofNat 64 (2 * index)))
    (remaining : t.regs.get? .x13 = some (BitVec.ofNat 64 slots.length))
    (peer : t.regs.get? .x14 = some key) :
    ∃ final, ClosedExecution base stop (PeerSafe p base table query output stop count)
      t (scanTrace base output key (table + BitVec.ofNat 64 (2 * index)) slots) final ∧
      Stable p s final ∧ final.regs.get? .x10 = some 0#64 ∧
      final.mem = (patchWord s (p.physical output) (membership key slots)).mem := by
  induction slots generalizing t index with
  | nil =>
    let next := jumpAdvanced base 2 t (sitePC base 11)
    have addr : sitePC base 2 + sign_extend (m := 64) (22#13) = sitePC base 11 := by
      simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl
    have even : Sail.BitVec.access (sitePC base 11) 0 = 0#1 :=
      aligned_offset base entry.even 26 (by decide)
    have zero := branch_prefix entry stable (Stable.codeImage same entry.image) 2 pc
      (.Regidx 13) (.Regidx 0) 0 0 true 22 rfl
      (fun u regs => reg13 u 0 (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact remaining))
      (fun u _ => read_x0 u) addr even
    change Prefix p base stop table query output count t [siteObservation base 2 t] next at zero
    rw [observe_quiet _ _ _ (by decide)] at zero
    obtain ⟨finish, path, effects, result, memory⟩ :=
      finish_missing entry (stable_jump stable : Stable p s next) same (jump_pc _ _ _ _)
    exact ⟨finish, zero _ _ path, effects, result, memory⟩
  | cons slot rest ih =>
    let address := table + BitVec.ofNat 64 (2 * index)
    let n := BitVec.ofNat 64 (rest.length + 1)
    have inTable : index < count := by simp only [List.length_cons] at bounded; omega
    have lengthFit : rest.length + 1 < 2^64 := by
      have limit := entry.geometry.countFits
      unfold capacity at limit
      simp only [List.length_cons] at bounded
      omega
    have nonzero : n ≠ 0#64 := countNZ lengthFit
    have slotBounds := slot_bounds entry.geometry inTable
    have addressEven : address.toNat % 2 = 0 := by
      have fit : 2 * index < 2^64 := by omega
      have total : table.toNat + 2 * index < 2^64 := by omega
      simpa [address, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit,
        Nat.mod_eq_of_lt total] using slotBounds.1
    obtain ⟨record, otherRecords⟩ := records
    have ramValue : mappedBytes (p.view t) address 2 = slot := by
      simpa only [Placement.view, same] using record
    let a := fallthrough base 2 t
    have oldImage := Stable.codeImage same entry.image
    have branchEmpty := branch_prefix (target := sitePC base 11) entry stable oldImage 2 pc (.Regidx 13) (.Regidx 0)
      n 0 true 22 rfl
      (fun u regs => reg13 u n (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact remaining))
      (fun u _ => read_x0 u)
      (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
      (aligned_offset base entry.even 26 (by decide))
    have stayed : Prefix p base stop table query output count t [siteObservation base 2 t] a := by
      simpa [a, nonzero] using branchEmpty
    have aStable : Stable p s a := stable_fallthrough stable
    have aPC : a.regs.get? .PC = some (sitePC base 3) := by
        simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using
          fall_pc base 2 t
    have aCursor : a.regs.get? .x11 = some address :=
      (fall_register _ _ _ _ (by decide) (by decide)).trans cursor
    let b := writeAdvanced base 3 a .x15 (slot.zeroExtend 64)
    have fetchSlot := slot_prefix entry aStable oldImage 3 aPC (.Regidx 15) rfl
      (ptr := address) (by exact BitVec.add_zero _) (loan := Borrowed.slot ⟨index, inTable⟩) addressEven
      (fun u regs => reg11 u address (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact aCursor))
      .x15 rfl (by decide) put15
    have aValue : mappedBytes (p.view a) address 2 = slot := ramValue
    rw [aValue] at fetchSlot
    have bStable : Stable p s b := stable_written _ rfl aStable
    have bPC : b.regs.get? .PC = some (sitePC base 4) := by
        simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using
          written_pc base 3 a .x15 (slot.zeroExtend 64)
    have bSlot : b.regs.get? .x15 = some (slot.zeroExtend 64) :=
      read_written_same _ _ _ _ _ (by decide)
    have bKey : b.regs.get? .x14 = some key :=
      (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((fall_register _ _ _ _ (by decide) (by decide)).trans peer)
    have compare := branch_prefix (target := sitePC base 8) entry bStable oldImage 4 bPC (.Regidx 15) (.Regidx 14)
      (slot.zeroExtend 64) key true 10 rfl
      (fun u regs => reg15 u _ (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact bSlot))
      (fun u regs => reg14 u _ (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact bKey))
      (by simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl)
      (aligned_offset base entry.even 20 (by decide))
    rw [observe_quiet _ _ _ (by decide)] at stayed compare
    rw [observe3 base address a aCursor] at fetchSlot
    by_cases hit : slot.zeroExtend 64 = key
    · let c := jumpAdvanced base 4 b (sitePC base 8)
      have taken : Prefix p base stop table query output count b [event base 4] c := by
        simpa [c, hit] using compare
      have checked := stayed.append (fetchSlot.append taken)
      obtain ⟨final, run, effects, result, memory⟩ :=
        finish_present entry (stable_jump bStable : Stable p s c) same (jump_pc _ _ _ _)
      rw [scanTrace, if_pos hit, membership_cons, if_pos hit]
      exact ⟨final, checked _ _ run, effects, result, memory⟩
    · let c := fallthrough base 4 b
      have notTaken : Prefix p base stop table query output count b [event base 4] c := by
        simpa [c, hit] using compare
      have first := stayed.append (fetchSlot.append notTaken)
      have cPC : c.regs.get? .PC = some (sitePC base 5) := by
        simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using
          fall_pc base 4 b
      have cStable : Stable p s c := stable_fallthrough bStable
      have cCursor : c.regs.get? .x11 = some address :=
        (fall_register _ _ _ _ (by decide) (by decide)).trans
          ((read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans aCursor)
      have cCount : c.regs.get? .x13 = some n := by
        dsimp only [c, b, a]
        rw [fall_register _ _ _ _ (by decide) (by decide),
          read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
          fall_register _ _ _ _ (by decide) (by decide)]
        exact remaining
      let d := writeAdvanced base 5 c .x11 (address + 2)
      have advance := add_prefix entry cStable oldImage 5 cPC (.Regidx 11) (.Regidx 11)
        2 address rfl
        (fun u regs => reg11 u address (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact cCursor))
        .x11 rfl (by decide) put11
      have dPC : d.regs.get? .PC = some (sitePC base 6) := by
        simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using
          written_pc base 5 c .x11 (address + 2)
      have dStable : Stable p s d := stable_written _ rfl cStable
      have dCount : d.regs.get? .x13 = some n :=
        (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans cCount
      let e := writeAdvanced base 6 d .x13 (n + (-1#64))
      have decrement := add_prefix entry dStable oldImage 6 dPC (.Regidx 13) (.Regidx 13)
        (-1) n rfl
        (fun u regs => reg13 u n (by rw [regs, prepared_register _ _ _ _ (by decide)]; exact dCount))
        .x13 rfl (by decide) put13
      have ePC : e.regs.get? .PC = some (sitePC base 7) := by
        simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using
          written_pc base 6 d .x13 (n + (-1#64))
      have eStable : Stable p s e := stable_written _ rfl dStable
      let f := jumpAdvanced base 7 e (sitePC base 2)
      have fromBack : sitePC base 7 + sign_extend (m := 64) (-14#21) = sitePC base 2 := by
        simp [sitePC, siteAt, sites, BitVec.add_assoc]; rfl
      have again := jump_prefix entry eStable oldImage 7 ePC (-14) rfl fromBack
        (aligned_offset base entry.even 4 (by decide))
      have fStable : Stable p s f := stable_jump eStable
      have fCursor : f.regs.get? .x11 = some (table + BitVec.ofNat 64 (2 * (index + 1))) := by
        rw [show f = jumpAdvanced base 7 e (sitePC base 2) from rfl,
          jump_register _ _ _ _ _ (by decide) (by decide),
          show e = writeAdvanced base 6 d .x13 (n + (-1#64)) from rfl,
          read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
          show d = writeAdvanced base 5 c .x11 (address + 2) from rfl,
          read_written_same _ _ _ _ _ (by decide)]
        simp [address, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      have fCount : f.regs.get? .x13 = some (BitVec.ofNat 64 rest.length) := by
        rw [show f = jumpAdvanced base 7 e (sitePC base 2) from rfl,
          jump_register _ _ _ _ _ (by decide) (by decide),
          show e = writeAdvanced base 6 d .x13 (n + (-1#64)) from rfl,
          read_written_same _ _ _ _ _ (by decide)]
        simp [n, BitVec.ofNat_add, BitVec.add_assoc]
      have fKey : f.regs.get? .x14 = some key := by
        dsimp only [f, e, d, c]
        rw [jump_register _ _ _ _ _ (by decide) (by decide),
          read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
          read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
          fall_register _ _ _ _ (by decide) (by decide)]
        exact bKey
      have nextBound : index + 1 + rest.length = count := by
        simp only [List.length_cons] at bounded
        omega
      obtain ⟨finish, body, effects, status, memory⟩ :=
        ih f (index + 1) nextBound otherRecords fStable same (jump_pc _ _ _ _) fCursor fCount fKey
      rw [observe_quiet _ _ _ (by decide)] at advance decrement again
      have continuation := first.append (advance.append (decrement.append again))
      have cursorStep : address + 2 = table + BitVec.ofNat 64 (2 * (index + 1)) := by
        simp [address, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
      rw [scanTrace, if_neg hit, membership_cons, if_neg hit]
      change ∃ final, ClosedExecution base stop _ t
        ([event base 2, event base 3 (some (address, 2)), event base 4] ++
          ([event base 5, event base 6, event base 7] ++ scanTrace base output key (address + 2) rest)) final ∧ _
      rw [cursorStep, ← List.append_assoc]
      exact ⟨finish, continuation _ _ body, effects, status, memory⟩

end Libp2p.SeenDelivered.RISCV64
