import Proofs.McDropTailRISCV64Branch
noncomputable section
namespace Libp2p.McDropTail.RISCV64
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
      (if x ≠ 0 then put m .nextPC (sitePC c.base 6) else m) := by
  let m := prepared c.base 3 t
  have cur : m.regs.get? .PC = some (sitePC c.base 3) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 3 + sign_extend (m := 64) (12#13) = sitePC c.base 6 := by
    change c.base + 12#64 + (12#64) = c.base + 24#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 6) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 24 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 0) false x 0 _ _ (12#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

private theorem execute_jump5 (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (72) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (72) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (72 : BitVec 21) = 72 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump5 (e : Boundary c p s) (l : Live c p s t 5) :
    (executeScalar (siteAt 5).scalar).run (prepared c.base 5 t) = .ok (.Retire_Success ())
      (put (prepared c.base 5 t) .nextPC (sitePC c.base 23)) := by
  have cur : (prepared c.base 5 t).regs.get? .PC = some (sitePC c.base 5) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 5 + (72) = sitePC c.base 23 := by
    change c.base + 20#64 + (72#64) = c.base + 92#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump5 _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 92 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


end Libp2p.McDropTail.RISCV64
