import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.SeenAddRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.SeenAdd.RISCV64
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

variable {i j : Fin 63}

theorem branch7 (e : Boundary c p s) (l : Live c p s t 7) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 7 t
    (executeScalar (siteAt 7).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 15) else m) := by
  let m := prepared c.base 7 t
  have cur : m.regs.get? .PC = some (sitePC c.base 7) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 7 + sign_extend (m := 64) (32#13) = sitePC c.base 15 := by
    change c.base + 28#64 + (32#64) = c.base + 60#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 15) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 60 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 14) (.Regidx 15)
    (32#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch53 (e : Boundary c p s) (l : Live c p s t 53) {x y : Address}
    (left : t.regs.get? .x13 = some x) (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 53 t
    (executeScalar (siteAt 53).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 55) else m) := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (8#13) = sitePC c.base 55 := by
    change c.base + 212#64 + (8#64) = c.base + 220#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 55) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 220 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 13) (.Regidx 14)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1


end Libp2p.SeenAdd.RISCV64
