import Proofs.SlotRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnOpenStreamRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.OnOpenStream.RISCV64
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

theorem branch11 (e : Boundary c p s) (l : Live c p s t 11) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 11 t
    (executeScalar (siteAt 11).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 68) else m) := by
  let m := prepared c.base 11 t
  have cur : m.regs.get? .PC = some (sitePC c.base 11) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 11 + sign_extend (m := 64) (228#13) = sitePC c.base 68 := by
    change c.base + 44#64 + (228#64) = c.base + 272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 68) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 14) (.Regidx 0)
    (228#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch24 (e : Boundary c p s) (l : Live c p s t 24) {x y : Address}
    (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 24 t
    (executeScalar (siteAt 24).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 68) else m) := by
  let m := prepared c.base 24 t
  have cur : m.regs.get? .PC = some (sitePC c.base 24) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 24 + sign_extend (m := 64) (176#13) = sitePC c.base 68 := by
    change c.base + 96#64 + (176#64) = c.base + 272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 68) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 15) (.Regidx 16)
    (176#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch37 (e : Boundary c p s) (l : Live c p s t 37) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 37 t
    (executeScalar (siteAt 37).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 68) else m) := by
  let m := prepared c.base 37 t
  have cur : m.regs.get? .PC = some (sitePC c.base 37) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 37 + sign_extend (m := 64) (124#13) = sitePC c.base 68 := by
    change c.base + 148#64 + (124#64) = c.base + 272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 68) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 12) (.Regidx 0)
    (124#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch67 (e : Boundary c p s) (l : Live c p s t 67) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 67 t
    (executeScalar (siteAt 67).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 87) else m) := by
  let m := prepared c.base 67 t
  have cur : m.regs.get? .PC = some (sitePC c.base 67) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 67 + sign_extend (m := 64) (80#13) = sitePC c.base 87 := by
    change c.base + 268#64 + (80#64) = c.base + 348#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 87) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 348 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 13) (.Regidx 0)
    (80#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch75 (e : Boundary c p s) (l : Live c p s t 75) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 75 t
    (executeScalar (siteAt 75).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 87) else m) := by
  let m := prepared c.base 75 t
  have cur : m.regs.get? .PC = some (sitePC c.base 75) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 75 + sign_extend (m := 64) (48#13) = sitePC c.base 87 := by
    change c.base + 300#64 + (48#64) = c.base + 348#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 87) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 348 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 10) (.Regidx 0)
    (48#13) _ cur lhs rfl dest aligned (e.profile _ prep).1


end Libp2p.OnOpenStream.RISCV64
