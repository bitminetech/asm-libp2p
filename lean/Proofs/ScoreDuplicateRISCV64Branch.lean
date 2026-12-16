import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.ScoreDuplicateRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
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

theorem branch9 (e : Boundary c p s) (l : Live c p s t 9) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 9 t
    (executeScalar (siteAt 9).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 40) else m) := by
  let m := prepared c.base 9 t
  have cur : m.regs.get? .PC = some (sitePC c.base 9) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 9 + sign_extend (m := 64) (124#13) = sitePC c.base 40 := by
    change c.base + 36#64 + (124#64) = c.base + 160#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 40) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 160 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := (show (rX_bits (.Regidx 0)).run m = .ok 0#64 m from rfl)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 14) (.Regidx 0)
    (124#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch13 (e : Boundary c p s) (l : Live c p s t 13) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 13 t
    (executeScalar (siteAt 13).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 33) else m) := by
  let m := prepared c.base 13 t
  have cur : m.regs.get? .PC = some (sitePC c.base 13) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 13 + sign_extend (m := 64) (80#13) = sitePC c.base 33 := by
    change c.base + 52#64 + (80#64) = c.base + 132#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 33) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 132 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 14) (.Regidx 17)
    (80#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 54) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (156#13) = sitePC c.base 54 := by
    change c.base + 60#64 + (156#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 14) (.Regidx 17)
    (156#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch25 (e : Boundary c p s) (l : Live c p s t 25) {x y : Address}
    (left : t.regs.get? .x17 = some x) (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 25 t
    (executeScalar (siteAt 25).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 54) else m) := by
  let m := prepared c.base 25 t
  have cur : m.regs.get? .PC = some (sitePC c.base 25) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (116#13) = sitePC c.base 54 := by
    change c.base + 100#64 + (116#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 17) (.Regidx 14)
    (116#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch41 (e : Boundary c p s) (l : Live c p s t 41) {x : Address}
    (left : t.regs.get? .x17 = some x) :
    let m := prepared c.base 41 t
    (executeScalar (siteAt 41).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 54) else m) := by
  let m := prepared c.base 41 t
  have cur : m.regs.get? .PC = some (sitePC c.base 41) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 41 + sign_extend (m := 64) (52#13) = sitePC c.base 54 := by
    change c.base + 164#64 + (52#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := (show (rX_bits (.Regidx 0)).run m = .ok 0#64 m from rfl)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 17) (.Regidx 0)
    (52#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch44 (e : Boundary c p s) (l : Live c p s t 44) {x y : Address}
    (left : t.regs.get? .x17 = some x) (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 44 t
    (executeScalar (siteAt 44).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 54) else m) := by
  let m := prepared c.base 44 t
  have cur : m.regs.get? .PC = some (sitePC c.base 44) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 44 + sign_extend (m := 64) (40#13) = sitePC c.base 54 := by
    change c.base + 176#64 + (40#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 17) (.Regidx 14)
    (40#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem jump32 (e : Boundary c p s) (l : Live c p s t 32) :
    Edge c 32 t (redirect c.base 32 54 t) ∧ Live c p s (redirect c.base 32 54 t) 54 := by
  let m := prepared c.base 32 t
  have cur : m.regs.get? .PC = some (sitePC c.base 32) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 32 + sign_extend (m := 64) (88#21) = sitePC c.base 54 := by
    change c.base + 128#64 + (88#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 32)
    (sequentialTarget c.base 32) _ (88#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)


theorem jump39 (e : Boundary c p s) (l : Live c p s t 39) :
    Edge c 39 t (redirect c.base 39 54 t) ∧ Live c p s (redirect c.base 39 54 t) 54 := by
  let m := prepared c.base 39 t
  have cur : m.regs.get? .PC = some (sitePC c.base 39) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 39 + sign_extend (m := 64) (60#21) = sitePC c.base 54 := by
    change c.base + 156#64 + (60#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 39)
    (sequentialTarget c.base 39) _ (60#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



end Libp2p.ScoreDuplicate.RISCV64
