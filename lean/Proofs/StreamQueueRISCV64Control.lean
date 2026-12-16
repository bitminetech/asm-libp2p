import Proofs.StreamQueueRISCV64Branch
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem branch3 (e : Boundary c p s) (l : Live c p s t 3) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 3 t
    (executeScalar (siteAt 3).scalar).run m = .ok (.Retire_Success ())
      (if x = 0 then put m .nextPC (sitePC c.base 35) else m) := by
  let m := prepared c.base 3 t
  have cur : m.regs.get? .PC = some (sitePC c.base 3) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 3 + sign_extend (m := 64) (128#13) = sitePC c.base 35 := by
    change c.base + 12#64 + (128#64) = c.base + 140#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 35) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 140 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 0) true x 0 _ _ (128#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

theorem branch12 (e : Boundary c p s) (l : Live c p s t 12) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 12 t
    (executeScalar (siteAt 12).scalar).run m = .ok (.Retire_Success ())
      (if x = 0 then put m .nextPC (sitePC c.base 37) else m) := by
  let m := prepared c.base 12 t
  have cur : m.regs.get? .PC = some (sitePC c.base 12) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 12 + sign_extend (m := 64) (100#13) = sitePC c.base 37 := by
    change c.base + 48#64 + (100#64) = c.base + 148#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 37) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 148 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 13) (.Regidx 0) true x 0 _ _ (100#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

theorem branch19 (e : Boundary c p s) (l : Live c p s t 19) {x : Address}
    (left : t.regs.get? .x16 = some x) (right : t.regs.get? .x5 = some (-1)) :
    let m := prepared c.base 19 t
    (executeScalar (siteAt 19).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ -1 then put m .nextPC (sitePC c.base 22) else m) := by
  let m := prepared c.base 19 t
  have cur : m.regs.get? .PC = some (sitePC c.base 19) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 19 + sign_extend (m := 64) (12#13) = sitePC c.base 22 := by
    change c.base + 76#64 + (12#64) = c.base + 88#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 22) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 88 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) false x (-1) _ _ (12#13)
    cur lhs (reg5 m _ ((prepare_read (by decide)).trans right)) dest aligned (e.profile _ prep).1
  by_cases test : x = 18446744073709551615#64 <;> simpa [test] using ex

theorem branch34 (e : Boundary c p s) (l : Live c p s t 34) {x : Address}
    (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 34 t
    (executeScalar (siteAt 34).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0 then put m .nextPC (sitePC c.base 29) else m) := by
  let m := prepared c.base 34 t
  have cur : m.regs.get? .PC = some (sitePC c.base 34) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 34 + sign_extend (m := 64) (-20#13) = sitePC c.base 29 := by
    change c.base + 136#64 + (-20#64) = c.base + 116#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 29) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 116 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 0) false x 0 _ _ (-20#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

private theorem execute_jump (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (8) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (8) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (8 : BitVec 21) = 8 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


private theorem execute_long (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (12) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (12) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (12 : BitVec 21) = 12 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump21 (e : Boundary c p s) (l : Live c p s t 21) :
    (executeScalar (siteAt 21).scalar).run (prepared c.base 21 t) = .ok (.Retire_Success ())
      (put (prepared c.base 21 t) .nextPC (sitePC c.base 24)) := by
  have cur : (prepared c.base 21 t).regs.get? .PC = some (sitePC c.base 21) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + (12) = sitePC c.base 24 := by
    change c.base + 84#64 + (12#64) = c.base + 96#64
    rw [BitVec.add_assoc];rfl
  exact execute_long _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 96 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


theorem jump36 (e : Boundary c p s) (l : Live c p s t 36) :
    (executeScalar (siteAt 36).scalar).run (prepared c.base 36 t) = .ok (.Retire_Success ())
      (put (prepared c.base 36 t) .nextPC (sitePC c.base 38)) := by
  have cur : (prepared c.base 36 t).regs.get? .PC = some (sitePC c.base 36) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 36 + (8) = sitePC c.base 38 := by
    change c.base + 144#64 + (8#64) = c.base + 152#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1



end Libp2p.StreamQueue.RISCV64
