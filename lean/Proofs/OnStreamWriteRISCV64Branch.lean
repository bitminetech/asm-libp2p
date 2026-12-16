import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnStreamWriteRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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

variable {i j : Fin 39}

theorem branch9 (e : Boundary c p s) (l : Live c p s t 9) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 9 t
    (executeScalar (siteAt 9).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 35) else m) := by
  let m := prepared c.base 9 t
  have cur : m.regs.get? .PC = some (sitePC c.base 9) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 9 + sign_extend (m := 64) (104#13) = sitePC c.base 35 := by
    change c.base + 36#64 + (104#64) = c.base + 140#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 35) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 140 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 13) (.Regidx 0) true x 0#64 _ _ (104#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 35) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (80#13) = sitePC c.base 35 := by
    change c.base + 60#64 + (80#64) = c.base + 140#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 35) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 140 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) false x 0#64 _ _ (80#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch22 (e : Boundary c p s) (l : Live c p s t 22) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 22 t
    (executeScalar (siteAt 22).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 29) else m) := by
  let m := prepared c.base 22 t
  have cur : m.regs.get? .PC = some (sitePC c.base 22) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 22 + sign_extend (m := 64) (28#13) = sitePC c.base 29 := by
    change c.base + 88#64 + (28#64) = c.base + 116#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 29) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 116 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 15) 28 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch28 (e : Boundary c p s) (l : Live c p s t 28) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 28 t
    (executeScalar (siteAt 28).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 35) else m) := by
  let m := prepared c.base 28 t
  have cur : m.regs.get? .PC = some (sitePC c.base 28) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 28 + sign_extend (m := 64) (28#13) = sitePC c.base 35 := by
    change c.base + 112#64 + (28#64) = c.base + 140#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 35) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 140 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 10) (.Regidx 0) true x 0#64 _ _ (28#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex


end Libp2p.OnStreamWrite.RISCV64
