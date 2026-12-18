import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnPartialSendRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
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

variable {i j : Fin 64}

theorem branch6 (e : Boundary c p s) (l : Live c p s t 6) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 6 t
    (executeScalar (siteAt 6).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 60) else m) := by
  let m := prepared c.base 6 t
  have cur : m.regs.get? .PC = some (sitePC c.base 6) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 6 + sign_extend (m := 64) (216#13) = sitePC c.base 60 := by
    change c.base + 24#64 + (216#64) = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 0)
    (216#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch11 (e : Boundary c p s) (l : Live c p s t 11) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 11 t
    (executeScalar (siteAt 11).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 60) else m) := by
  let m := prepared c.base 11 t
  have cur : m.regs.get? .PC = some (sitePC c.base 11) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 11 + sign_extend (m := 64) (196#13) = sitePC c.base 60 := by
    change c.base + 44#64 + (196#64) = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 14) (.Regidx 15)
    (196#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch22 (e : Boundary c p s) (l : Live c p s t 22) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x13 = some y) :
    let m := prepared c.base 22 t
    (executeScalar (siteAt 22).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 60) else m) := by
  let m := prepared c.base 22 t
  have cur : m.regs.get? .PC = some (sitePC c.base 22) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 22 + sign_extend (m := 64) (152#13) = sitePC c.base 60 := by
    change c.base + 88#64 + (152#64) = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg13 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 5) (.Regidx 13)
    (152#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch25 (e : Boundary c p s) (l : Live c p s t 25) {x : Address}
    (left : t.regs.get? .x16 = some x) :
    let m := prepared c.base 25 t
    (executeScalar (siteAt 25).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 60) else m) := by
  let m := prepared c.base 25 t
  have cur : m.regs.get? .PC = some (sitePC c.base 25) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (140#13) = sitePC c.base 60 := by
    change c.base + 100#64 + (140#64) = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 16) (.Regidx 0)
    (140#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch29 (e : Boundary c p s) (l : Live c p s t 29) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 29 t
    (executeScalar (siteAt 29).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 29 t
  have cur : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 29 + sign_extend (m := 64) (88#13) = sitePC c.base 51 := by
    change c.base + 116#64 + (88#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 0)
    (88#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch34 (e : Boundary c p s) (l : Live c p s t 34) {x y : Address}
    (left : t.regs.get? .x13 = some x) (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 34 t
    (executeScalar (siteAt 34).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 34 t
  have cur : m.regs.get? .PC = some (sitePC c.base 34) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 34 + sign_extend (m := 64) (68#13) = sitePC c.base 51 := by
    change c.base + 136#64 + (68#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 14)
    (68#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch47 (e : Boundary c p s) (l : Live c p s t 47) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 47 t
    (executeScalar (siteAt 47).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 47 t
  have cur : m.regs.get? .PC = some (sitePC c.base 47) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 47 + sign_extend (m := 64) (16#13) = sitePC c.base 51 := by
    change c.base + 188#64 + (16#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 0)
    (16#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch53 (e : Boundary c p s) (l : Live c p s t 53) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 53 t
    (executeScalar (siteAt 53).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 60) else m) := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (28#13) = sitePC c.base 60 := by
    change c.base + 212#64 + (28#64) = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 0)
    (28#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem jump50 (e : Boundary c p s) (l : Live c p s t 50) :
    Edge c 50 t (redirect c.base 50 55 t) ∧ Live c p s (redirect c.base 50 55 t) 55 := by
  let m := prepared c.base 50 t
  have cur : m.regs.get? .PC = some (sitePC c.base 50) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 50 + sign_extend (m := 64) (20#21) = sitePC c.base 55 := by
    change c.base + 200#64 + (20#64) = c.base + 220#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 55) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 220 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 50)
    (sequentialTarget c.base 50) _ (20#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



end Libp2p.OnPartialSend.RISCV64
