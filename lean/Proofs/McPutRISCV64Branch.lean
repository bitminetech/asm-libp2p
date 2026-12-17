import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.McPutRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.McPut.RISCV64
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

variable {i j : Fin 58}

theorem branch6 (e : Boundary c p s) (l : Live c p s t 6) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 6 t
    (executeScalar (siteAt 6).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 9) else m) := by
  let m := prepared c.base 6 t
  have cur : m.regs.get? .PC = some (sitePC c.base 6) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 6 + sign_extend (m := 64) (12#13) = sitePC c.base 9 := by
    change c.base + 24#64 + (12#64) = c.base + 36#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 9) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 36 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 14) (.Regidx 15)
    (12#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch45 (e : Boundary c p s) (l : Live c p s t 45) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 45 t
    (executeScalar (siteAt 45).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 43) else m) := by
  let m := prepared c.base 45 t
  have cur : m.regs.get? .PC = some (sitePC c.base 45) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 45 + sign_extend (m := 64) (8184#13) = sitePC c.base 43 := by
    change c.base + 180#64 + (-8#64) = c.base + 172#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 43) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 172 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 14) (.Regidx 15)
    (8184#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch48 (e : Boundary c p s) (l : Live c p s t 48) {x y : Address}
    (left : t.regs.get? .x13 = some x) (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 48 t
    (executeScalar (siteAt 48).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 50) else m) := by
  let m := prepared c.base 48 t
  have cur : m.regs.get? .PC = some (sitePC c.base 48) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 48 + sign_extend (m := 64) (8#13) = sitePC c.base 50 := by
    change c.base + 192#64 + (8#64) = c.base + 200#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 50) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 200 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 13) (.Regidx 14)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1


end Libp2p.McPut.RISCV64
