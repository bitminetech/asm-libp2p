import Proofs.SeenDeliveredRISCV64Operations

namespace Libp2p.SeenDelivered.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.ShellAddress.RISCV64 (aligned_at)

theorem reg10 (s : Machine) (v : Address) (h : s.regs.get? .x10 = some v) :
    (rX_bits (.Regidx 10)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x10 v h]

theorem reg11 (s : Machine) (v : Address) (h : s.regs.get? .x11 = some v) :
    (rX_bits (.Regidx 11)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x11 v h]

theorem reg13 (s : Machine) (v : Address) (h : s.regs.get? .x13 = some v) :
    (rX_bits (.Regidx 13)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x13 v h]

theorem reg14 (s : Machine) (v : Address) (h : s.regs.get? .x14 = some v) :
    (rX_bits (.Regidx 14)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x14 v h]

theorem reg15 (s : Machine) (v : Address) (h : s.regs.get? .x15 = some v) :
    (rX_bits (.Regidx 15)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x15 v h]

theorem put10 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 10) v).run s = .ok () (put s .x10 v) := rfl

theorem put11 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 11) v).run s = .ok () (put s .x11 v) := rfl

theorem put13 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 13) v).run s = .ok () (put s .x13 v) := rfl

theorem put14 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 14) v).run s = .ok () (put s .x14 v) := rfl

theorem put15 (s : Machine) (v : Address) :
    (wX_bits (.Regidx 15) v).run s = .ok () (put s .x15 v) := rfl

theorem prepared_register (base : Address) (i : Fin 14) (s : Machine)
    (r : Register) (unchanged : r ≠ .nextPC) :
    (prepared base i s).regs.get? r = s.regs.get? r :=
  read_put_other _ _ _ _ unchanged

theorem written_pc (base : Address) (i : Fin 14) (s : Machine)
    (r : Register) (v : RegisterType r) :
    (writeAdvanced base i s r v).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem jump_pc (base : Address) (i : Fin 14) (s : Machine) (target : Address) :
    (jumpAdvanced base i s target).regs.get? .PC = some target := read_put _ _ _

theorem jump_register (base : Address) (i : Fin 14) (s : Machine) (target : Address)
    (r : Register) (notPC : r ≠ .PC) (notNextPC : r ≠ .nextPC) :
    (jumpAdvanced base i s target).regs.get? r = s.regs.get? r := by
  simp only [jumpAdvanced, prepared, read_put_other _ _ _ _ notPC,
    read_put_other _ _ _ _ notNextPC]

theorem fall_pc (base : Address) (i : Fin 14) (s : Machine) :
    (fallthrough base i s).regs.get? .PC = some (sequentialTarget base i) :=
  read_put _ _ _

theorem fall_register (base : Address) (i : Fin 14) (s : Machine)
    (r : Register) (notPC : r ≠ .PC) (notNextPC : r ≠ .nextPC) :
    (fallthrough base i s).regs.get? r = s.regs.get? r := by
  simp only [fallthrough, prepared, read_put_other _ _ _ _ notPC,
    read_put_other _ _ _ _ notNextPC]

theorem observe_quiet (base : Address) (i : Fin 14) (s : Machine)
    (none : i.val ∉ [0, 1, 3, 9, 11]) : siteObservation base i s = event base i := by
  obtain ⟨n, bound⟩ := i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at none
  have choose : n = 2 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨
      n = 10 ∨ n = 12 ∨ n = 13 := by omega
  rcases choose with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem observe0 (base query : Address) (s : Machine) (reg : s.regs.get? .x10 = some query) :
    siteObservation base 0 s = event base 0 (some (query + 8, 8)) := by
  change event base 0 ((s.regs.get? .x10).map (· + 8, 8)) = _
  rw [reg]
  rfl

theorem observe1 (base query : Address) (s : Machine) (reg : s.regs.get? .x10 = some query) :
    siteObservation base 1 s = event base 1 (some (query, 8)) := by
  change event base 1 ((s.regs.get? .x10).map (· + 0, 8)) = _
  rw [reg]
  simp

theorem observe3 (base table : Address) (s : Machine) (reg : s.regs.get? .x11 = some table) :
    siteObservation base 3 s = event base 3 (some (table, 2)) := by
  change event base 3 ((s.regs.get? .x11).map (· + 0, 2)) = _
  rw [reg]
  simp

theorem observe_store (base out : Address) (i : Fin 14) (s : Machine)
    (atStore : i.val = 9 ∨ i.val = 11) (reg : s.regs.get? .x12 = some out) :
    siteObservation base i s = event base i (some (out, 8)) := by
  obtain ⟨i, bound⟩ := i
  rcases atStore with rfl | rfl
  all_goals
    change event base _ ((s.regs.get? .x12).map (· + 0, 8)) = _
    rw [reg]
    simp

set_option linter.unusedSimpArgs false in
theorem setup_prefix {p : Placement} {s : Machine}
    {base table query output stop : Address} {count : Nat}
    (entry : Boundary p s base table query output stop count) :
    let key := mappedBytes (p.view s) query 8
    ∃ t, Prefix p base stop table query output count s (setupTrace base query) t ∧
      Stable p s t ∧ t.mem = s.mem ∧ t.regs.get? .PC = some (sitePC base 2) ∧
      t.regs.get? .x11 = some table ∧ t.regs.get? .x13 = some (BitVec.ofNat 64 count) ∧
      t.regs.get? .x14 = some key := by
  let key := mappedBytes (p.view s) query 8
  let a := writeAdvanced base 0 s .x13 (BitVec.ofNat 64 count)
  let t := writeAdvanced base 1 a .x14 key
  have stableA : Stable p s a := stable_written _ rfl (Stable.refl p s)
  have stableT : Stable p s t := stable_written _ rfl stableA
  have pcA : a.regs.get? .PC = some (sitePC base 1) := by
    simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using
      written_pc base 0 s .x13 (BitVec.ofNat 64 count)
  have atStart : s.regs.get? .PC = some (sitePC base 0) := by
    simpa [sitePC, siteAt, sites] using entry.pc
  have bound : query.toNat + 8 < 2^64 := by
    have fit := entry.geometry.queryFits
    omega
  have countAlign := aligned_at query 8 8 (Or.inr (Or.inr rfl))
    entry.geometry.queryAligned (by decide) bound
  have first := field_prefix entry (Stable.refl p s) entry.image 0 atStart
    (.Regidx 13) (.Regidx 10) 8 rfl (by rfl) (loan := Borrowed.countWord)
      countAlign (fun u regs => reg10 u _ (by
        rw [regs, prepared_register _ _ _ _ (by decide)]
        exact entry.queryPointer)) .x13 rfl (by decide) put13
  rw [entry.countHeader] at first
  have queryA : a.regs.get? .x10 = some query :=
    (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans entry.queryPointer
  have second := field_prefix entry stableA (Stable.codeImage (show a.mem = s.mem from rfl) entry.image)
    1 pcA (.Regidx 14) (.Regidx 10) 0 rfl (by exact BitVec.add_zero _) (loan := Borrowed.key)
      entry.geometry.queryAligned (fun u regs => reg10 u _ (by
        rw [regs, prepared_register _ _ _ _ (by decide)]
        exact queryA)) .x14 rfl (by decide) put14
  change Prefix p base stop table query output count a _ t at second
  have joined := first.append second
  rw [observe0 base query s entry.queryPointer, observe1 base query a queryA] at joined
  refine ⟨t, joined, stableT, rfl, ?_, ?_, ?_, read_written_same _ _ _ _ _ (by decide)⟩
  · simpa [sequentialTarget, sitePC, siteAt, sites, BitVec.add_assoc] using written_pc base 1 a .x14 key
  · rw [show t = writeAdvanced base 1 a .x14 key from rfl,
      read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans entry.statePointer
  · rw [show t = writeAdvanced base 1 a .x14 key from rfl,
      read_written_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact read_written_same _ _ _ _ _ (by decide)

end Libp2p.SeenDelivered.RISCV64
