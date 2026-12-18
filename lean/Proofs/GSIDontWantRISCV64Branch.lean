import Proofs.SlotRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.GSIDontWantRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.GSIDontWant.RISCV64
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

variable {i j : Fin 56}

theorem branch5 (e : Boundary c p s) (l : Live c p s t 5) {x : Address}
    (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 5 t
    (executeScalar (siteAt 5).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 52) else m) := by
  let m := prepared c.base 5 t
  have cur : m.regs.get? .PC = some (sitePC c.base 5) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 5 + sign_extend (m := 64) (188#13) = sitePC c.base 52 := by
    change c.base + 20#64 + (188#64) = c.base + 208#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 52) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 208 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 15) (.Regidx 0)
    (188#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch7 (e : Boundary c p s) (l : Live c p s t 7) {x y : Address}
    (left : t.regs.get? .x16 = some x) (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 7 t
    (executeScalar (siteAt 7).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 52) else m) := by
  let m := prepared c.base 7 t
  have cur : m.regs.get? .PC = some (sitePC c.base 7) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 7 + sign_extend (m := 64) (180#13) = sitePC c.base 52 := by
    change c.base + 28#64 + (180#64) = c.base + 208#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 52) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 208 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 16) (.Regidx 15)
    (180#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch11 (e : Boundary c p s) (l : Live c p s t 11) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 11 t
    (executeScalar (siteAt 11).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 52) else m) := by
  let m := prepared c.base 11 t
  have cur : m.regs.get? .PC = some (sitePC c.base 11) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 11 + sign_extend (m := 64) (164#13) = sitePC c.base 52 := by
    change c.base + 44#64 + (164#64) = c.base + 208#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 52) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 208 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 12) (.Regidx 0)
    (164#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch13 (e : Boundary c p s) (l : Live c p s t 13) {x y : Address}
    (left : t.regs.get? .x13 = some x) (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 13 t
    (executeScalar (siteAt 13).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 13 t
  have cur : m.regs.get? .PC = some (sitePC c.base 13) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 13 + sign_extend (m := 64) (136#13) = sitePC c.base 47 := by
    change c.base + 52#64 + (136#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 15)
    (136#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch18 (e : Boundary c p s) (l : Live c p s t 18) {x y : Address}
    (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 18 t
    (executeScalar (siteAt 18).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 18 t
  have cur : m.regs.get? .PC = some (sitePC c.base 18) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 18 + sign_extend (m := 64) (116#13) = sitePC c.base 47 := by
    change c.base + 72#64 + (116#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 15) (.Regidx 5)
    (116#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch22 (e : Boundary c p s) (l : Live c p s t 22) {x y : Address}
    (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 22 t
    (executeScalar (siteAt 22).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 22 t
  have cur : m.regs.get? .PC = some (sitePC c.base 22) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 22 + sign_extend (m := 64) (100#13) = sitePC c.base 47 := by
    change c.base + 88#64 + (100#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 15) (.Regidx 5)
    (100#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch25 (e : Boundary c p s) (l : Live c p s t 25) {x : Address}
    (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 25 t
    (executeScalar (siteAt 25).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 25 t
  have cur : m.regs.get? .PC = some (sitePC c.base 25) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (88#13) = sitePC c.base 47 := by
    change c.base + 100#64 + (88#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 15) (.Regidx 0)
    (88#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch30 (e : Boundary c p s) (l : Live c p s t 30) {x y : Address}
    (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 30 t
    (executeScalar (siteAt 30).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 30 t
  have cur : m.regs.get? .PC = some (sitePC c.base 30) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 30 + sign_extend (m := 64) (68#13) = sitePC c.base 47 := by
    change c.base + 120#64 + (68#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 15) (.Regidx 5)
    (68#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch35 (e : Boundary c p s) (l : Live c p s t 35) {x : Address}
    (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 35 t
    (executeScalar (siteAt 35).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 35 t
  have cur : m.regs.get? .PC = some (sitePC c.base 35) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 35 + sign_extend (m := 64) (48#13) = sitePC c.base 47 := by
    change c.base + 140#64 + (48#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 15) (.Regidx 0)
    (48#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem jump51 (e : Boundary c p s) (l : Live c p s t 51) :
    Edge c 51 t (redirect c.base 51 11 t) ∧ Live c p s (redirect c.base 51 11 t) 11 := by
  let m := prepared c.base 51 t
  have cur : m.regs.get? .PC = some (sitePC c.base 51) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 51 + sign_extend (m := 64) (2096992#21) = sitePC c.base 11 := by
    change c.base + 204#64 + (-160#64) = c.base + 44#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 11) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 44 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 51)
    (sequentialTarget c.base 51) _ (2096992#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



end Libp2p.GSIDontWant.RISCV64
