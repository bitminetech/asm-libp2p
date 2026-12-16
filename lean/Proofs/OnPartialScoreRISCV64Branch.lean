import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnPartialScoreRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.OnPartialScore.RISCV64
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

variable {i j : Fin 40}

theorem branch8 (e : Boundary c p s) (l : Live c p s t 8) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 8 t
    (executeScalar (siteAt 8).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 36) else m) := by
  let m := prepared c.base 8 t
  have cur : m.regs.get? .PC = some (sitePC c.base 8) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 8 + sign_extend (m := 64) (112#13) = sitePC c.base 36 := by
    change c.base + 32#64 + (112#64) = c.base + 144#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 36) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 144 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 14) (.Regidx 15)
    (112#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch19 (e : Boundary c p s) (l : Live c p s t 19) {x y : Address}
    (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x13 = some y) :
    let m := prepared c.base 19 t
    (executeScalar (siteAt 19).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 36) else m) := by
  let m := prepared c.base 19 t
  have cur : m.regs.get? .PC = some (sitePC c.base 19) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 19 + sign_extend (m := 64) (68#13) = sitePC c.base 36 := by
    change c.base + 76#64 + (68#64) = c.base + 144#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 36) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 144 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg13 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 15) (.Regidx 13)
    (68#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch25 (e : Boundary c p s) (l : Live c p s t 25) {x y : Address}
    (left : t.regs.get? .x13 = some x) (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 25 t
    (executeScalar (siteAt 25).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 36) else m) := by
  let m := prepared c.base 25 t
  have cur : m.regs.get? .PC = some (sitePC c.base 25) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (44#13) = sitePC c.base 36 := by
    change c.base + 100#64 + (44#64) = c.base + 144#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 36) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 144 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 14)
    (44#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch32 (e : Boundary c p s) (l : Live c p s t 32) {x y : Address}
    (left : t.regs.get? .x13 = some x) (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 32 t
    (executeScalar (siteAt 32).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 35) else m) := by
  let m := prepared c.base 32 t
  have cur : m.regs.get? .PC = some (sitePC c.base 32) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 32 + sign_extend (m := 64) (12#13) = sitePC c.base 35 := by
    change c.base + 128#64 + (12#64) = c.base + 140#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 35) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 140 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 13) (.Regidx 14)
    (12#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem jump34 (e : Boundary c p s) (l : Live c p s t 34) :
    Edge c 34 t (redirect c.base 34 36 t) ∧ Live c p s (redirect c.base 34 36 t) 36 := by
  let m := prepared c.base 34 t
  have cur : m.regs.get? .PC = some (sitePC c.base 34) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 34 + sign_extend (m := 64) (8#21) = sitePC c.base 36 := by
    change c.base + 136#64 + (8#64) = c.base + 144#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 36) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 144 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 34)
    (sequentialTarget c.base 34) _ (8#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)


end Libp2p.OnPartialScore.RISCV64
