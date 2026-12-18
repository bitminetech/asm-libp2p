import Proofs.SlotRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.QuicEmitRISCV64Link
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.QuicEmit.RISCV64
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


theorem branch22 (e : Boundary c p s) (l : Live c p s t 22) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 22 t
    (executeScalar (siteAt 22).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 32) else m) := by
  let m := prepared c.base 22 t
  have cur : m.regs.get? .PC = some (sitePC c.base 22) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 22 + sign_extend (m := 64) (40#13) = sitePC c.base 32 := by
    change c.base + 88#64 + (40#64) = c.base + 128#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 32) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 128 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (40#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch23 (e : Boundary c p s) (l : Live c p s t 23) {x : Address}
    (left : t.regs.get? .x22 = some x) :
    let m := prepared c.base 23 t
    (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 30) else m) := by
  let m := prepared c.base 23 t
  have cur : m.regs.get? .PC = some (sitePC c.base 23) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (28#13) = sitePC c.base 30 := by
    change c.base + 92#64 + (28#64) = c.base + 120#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 30) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 120 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg22 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 22) (.Regidx 0)
    (28#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch29 (e : Boundary c p s) (l : Live c p s t 29) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 29 t
    (executeScalar (siteAt 29).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 159) else m) := by
  let m := prepared c.base 29 t
  have cur : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 29 + sign_extend (m := 64) (520#13) = sitePC c.base 159 := by
    change c.base + 116#64 + (520#64) = c.base + 636#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 159) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 636 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 10) (.Regidx 0)
    (520#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch33 (e : Boundary c p s) (l : Live c p s t 33) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 33 t
    (executeScalar (siteAt 33).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 62) else m) := by
  let m := prepared c.base 33 t
  have cur : m.regs.get? .PC = some (sitePC c.base 33) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 33 + sign_extend (m := 64) (116#13) = sitePC c.base 62 := by
    change c.base + 132#64 + (116#64) = c.base + 248#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 62) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 248 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (116#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch43 (e : Boundary c p s) (l : Live c p s t 43) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 43 t
    (executeScalar (siteAt 43).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 43 t
  have cur : m.regs.get? .PC = some (sitePC c.base 43) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 43 + sign_extend (m := 64) (24#13) = sitePC c.base 49 := by
    change c.base + 172#64 + (24#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 10) (.Regidx 0)
    (24#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch50 (e : Boundary c p s) (l : Live c p s t 50) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 50 t
    (executeScalar (siteAt 50).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 159) else m) := by
  let m := prepared c.base 50 t
  have cur : m.regs.get? .PC = some (sitePC c.base 50) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 50 + sign_extend (m := 64) (436#13) = sitePC c.base 159 := by
    change c.base + 200#64 + (436#64) = c.base + 636#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 159) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 636 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 10) (.Regidx 0)
    (436#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch62 (e : Boundary c p s) (l : Live c p s t 62) {x : Address}
    (left : t.regs.get? .x22 = some x) :
    let m := prepared c.base 62 t
    (executeScalar (siteAt 62).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 157) else m) := by
  let m := prepared c.base 62 t
  have cur : m.regs.get? .PC = some (sitePC c.base 62) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 62 + sign_extend (m := 64) (380#13) = sitePC c.base 157 := by
    change c.base + 248#64 + (380#64) = c.base + 628#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 157) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 628 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg22 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 22) (.Regidx 0)
    (380#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch65 (e : Boundary c p s) (l : Live c p s t 65) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 65 t
    (executeScalar (siteAt 65).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 130) else m) := by
  let m := prepared c.base 65 t
  have cur : m.regs.get? .PC = some (sitePC c.base 65) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 65 + sign_extend (m := 64) (260#13) = sitePC c.base 130 := by
    change c.base + 260#64 + (260#64) = c.base + 520#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 130) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 520 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 6)
    (260#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch68 (e : Boundary c p s) (l : Live c p s t 68) {x y : Address}
    (left : t.regs.get? .x7 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 68 t
    (executeScalar (siteAt 68).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 157) else m) := by
  let m := prepared c.base 68 t
  have cur : m.regs.get? .PC = some (sitePC c.base 68) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 68 + sign_extend (m := 64) (356#13) = sitePC c.base 157 := by
    change c.base + 272#64 + (356#64) = c.base + 628#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 157) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 628 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 7) (.Regidx 6)
    (356#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch75 (e : Boundary c p s) (l : Live c p s t 75) {x y : Address}
    (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x23 = some y) :
    let m := prepared c.base 75 t
    (executeScalar (siteAt 75).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 77) else m) := by
  let m := prepared c.base 75 t
  have cur : m.regs.get? .PC = some (sitePC c.base 75) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 75 + sign_extend (m := 64) (8#13) = sitePC c.base 77 := by
    change c.base + 300#64 + (8#64) = c.base + 308#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 77) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 308 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg23 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 6) (.Regidx 23)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch78 (e : Boundary c p s) (l : Live c p s t 78) {x y : Address}
    (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x23 = some y) :
    let m := prepared c.base 78 t
    (executeScalar (siteAt 78).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 80) else m) := by
  let m := prepared c.base 78 t
  have cur : m.regs.get? .PC = some (sitePC c.base 78) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 78 + sign_extend (m := 64) (8#13) = sitePC c.base 80 := by
    change c.base + 312#64 + (8#64) = c.base + 320#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 80) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 320 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg23 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 6) (.Regidx 23)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch86 (e : Boundary c p s) (l : Live c p s t 86) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x10 = some y) :
    let m := prepared c.base 86 t
    (executeScalar (siteAt 86).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 159) else m) := by
  let m := prepared c.base 86 t
  have cur : m.regs.get? .PC = some (sitePC c.base 86) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 86 + sign_extend (m := 64) (292#13) = sitePC c.base 159 := by
    change c.base + 344#64 + (292#64) = c.base + 636#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 159) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 636 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg10 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 5) (.Regidx 10)
    (292#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch88 (e : Boundary c p s) (l : Live c p s t 88) {x y : Address}
    (left : t.regs.get? .x10 = some x) (right : t.regs.get? .x23 = some y) :
    let m := prepared c.base 88 t
    (executeScalar (siteAt 88).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 90) else m) := by
  let m := prepared c.base 88 t
  have cur : m.regs.get? .PC = some (sitePC c.base 88) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 88 + sign_extend (m := 64) (8#13) = sitePC c.base 90 := by
    change c.base + 352#64 + (8#64) = c.base + 360#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 90) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 360 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg23 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 10) (.Regidx 23)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch100 (e : Boundary c p s) (l : Live c p s t 100) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 100 t
    (executeScalar (siteAt 100).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 106) else m) := by
  let m := prepared c.base 100 t
  have cur : m.regs.get? .PC = some (sitePC c.base 100) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 100 + sign_extend (m := 64) (24#13) = sitePC c.base 106 := by
    change c.base + 400#64 + (24#64) = c.base + 424#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 106) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 424 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 10) (.Regidx 0)
    (24#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch107 (e : Boundary c p s) (l : Live c p s t 107) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 107 t
    (executeScalar (siteAt 107).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 159) else m) := by
  let m := prepared c.base 107 t
  have cur : m.regs.get? .PC = some (sitePC c.base 107) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 107 + sign_extend (m := 64) (208#13) = sitePC c.base 159 := by
    change c.base + 428#64 + (208#64) = c.base + 636#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 159) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 636 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 10) (.Regidx 0)
    (208#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch131 (e : Boundary c p s) (l : Live c p s t 131) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 131 t
    (executeScalar (siteAt 131).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 153) else m) := by
  let m := prepared c.base 131 t
  have cur : m.regs.get? .PC = some (sitePC c.base 131) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 131 + sign_extend (m := 64) (88#13) = sitePC c.base 153 := by
    change c.base + 524#64 + (88#64) = c.base + 612#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 153) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 612 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (88#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch133 (e : Boundary c p s) (l : Live c p s t 133) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 133 t
    (executeScalar (siteAt 133).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 153) else m) := by
  let m := prepared c.base 133 t
  have cur : m.regs.get? .PC = some (sitePC c.base 133) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 133 + sign_extend (m := 64) (80#13) = sitePC c.base 153 := by
    change c.base + 532#64 + (80#64) = c.base + 612#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 153) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 612 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 5) (.Regidx 0)
    (80#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch143 (e : Boundary c p s) (l : Live c p s t 143) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 143 t
    (executeScalar (siteAt 143).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 149) else m) := by
  let m := prepared c.base 143 t
  have cur : m.regs.get? .PC = some (sitePC c.base 143) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 143 + sign_extend (m := 64) (24#13) = sitePC c.base 149 := by
    change c.base + 572#64 + (24#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 10) (.Regidx 0)
    (24#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch150 (e : Boundary c p s) (l : Live c p s t 150) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 150 t
    (executeScalar (siteAt 150).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 159) else m) := by
  let m := prepared c.base 150 t
  have cur : m.regs.get? .PC = some (sitePC c.base 150) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 150 + sign_extend (m := 64) (36#13) = sitePC c.base 159 := by
    change c.base + 600#64 + (36#64) = c.base + 636#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 159) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 636 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 10) (.Regidx 0)
    (36#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch155 (e : Boundary c p s) (l : Live c p s t 155) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 155 t
    (executeScalar (siteAt 155).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 157) else m) := by
  let m := prepared c.base 155 t
  have cur : m.regs.get? .PC = some (sitePC c.base 155) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 155 + sign_extend (m := 64) (8#13) = sitePC c.base 157 := by
    change c.base + 620#64 + (8#64) = c.base + 628#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 157) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 628 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 5) (.Regidx 6)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem jump31 (e : Boundary c p s) (l : Live c p s t 31) :
    InstructionEdge c 31 t (redirect c.base 31 157 t) ∧ Live c p s (redirect c.base 31 157 t) 157 := by
  let m := prepared c.base 31 t
  have cur : m.regs.get? .PC = some (sitePC c.base 31) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 31 + sign_extend (m := 64) (504#21) = sitePC c.base 157 := by
    change c.base + 124#64 + (504#64) = c.base + 628#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 157) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 628 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 31)
    (sequentialTarget c.base 31) _ (504#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump48 (e : Boundary c p s) (l : Live c p s t 48) :
    InstructionEdge c 48 t (redirect c.base 48 50 t) ∧ Live c p s (redirect c.base 48 50 t) 50 := by
  let m := prepared c.base 48 t
  have cur : m.regs.get? .PC = some (sitePC c.base 48) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 48 + sign_extend (m := 64) (8#21) = sitePC c.base 50 := by
    change c.base + 192#64 + (8#64) = c.base + 200#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 50) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 200 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 48)
    (sequentialTarget c.base 48) _ (8#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump105 (e : Boundary c p s) (l : Live c p s t 105) :
    InstructionEdge c 105 t (redirect c.base 105 107 t) ∧ Live c p s (redirect c.base 105 107 t) 107 := by
  let m := prepared c.base 105 t
  have cur : m.regs.get? .PC = some (sitePC c.base 105) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 105 + sign_extend (m := 64) (8#21) = sitePC c.base 107 := by
    change c.base + 420#64 + (8#64) = c.base + 428#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 107) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 428 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 105)
    (sequentialTarget c.base 105) _ (8#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump129 (e : Boundary c p s) (l : Live c p s t 129) :
    InstructionEdge c 129 t (redirect c.base 129 63 t) ∧ Live c p s (redirect c.base 129 63 t) 63 := by
  let m := prepared c.base 129 t
  have cur : m.regs.get? .PC = some (sitePC c.base 129) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 129 + sign_extend (m := 64) (2096888#21) = sitePC c.base 63 := by
    change c.base + 516#64 + (18446744073709551352#64) = c.base + 252#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 63) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 252 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 129)
    (sequentialTarget c.base 129) _ (2096888#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump148 (e : Boundary c p s) (l : Live c p s t 148) :
    InstructionEdge c 148 t (redirect c.base 148 150 t) ∧ Live c p s (redirect c.base 148 150 t) 150 := by
  let m := prepared c.base 148 t
  have cur : m.regs.get? .PC = some (sitePC c.base 148) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 148 + sign_extend (m := 64) (8#21) = sitePC c.base 150 := by
    change c.base + 592#64 + (8#64) = c.base + 600#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 150) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 600 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 148)
    (sequentialTarget c.base 148) _ (8#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump158 (e : Boundary c p s) (l : Live c p s t 158) :
    InstructionEdge c 158 t (redirect c.base 158 160 t) ∧ Live c p s (redirect c.base 158 160 t) 160 := by
  let m := prepared c.base 158 t
  have cur : m.regs.get? .PC = some (sitePC c.base 158) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 158 + sign_extend (m := 64) (8#21) = sitePC c.base 160 := by
    change c.base + 632#64 + (8#64) = c.base + 640#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 160) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 640 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 158)
    (sequentialTarget c.base 158) _ (8#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)


end Libp2p.QuicEmit.RISCV64
