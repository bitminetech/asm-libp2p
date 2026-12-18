import Proofs.SlotRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MplexEmitRISCV64Link
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MplexEmit.RISCV64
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

open IdxFind.RISCV64 (reg28)


theorem branch26 (e : Boundary c p s) (l : Live c p s t 26) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 26 t
    (executeScalar (siteAt 26).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 34) else m) := by
  let m := prepared c.base 26 t
  have cur : m.regs.get? .PC = some (sitePC c.base 26) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 26 + sign_extend (m := 64) (32#13) = sitePC c.base 34 := by
    change c.base + 104#64 + (32#64) = c.base + 136#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 34) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 136 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (32#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch29 (e : Boundary c p s) (l : Live c p s t 29) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 29 t
    (executeScalar (siteAt 29).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 149) else m) := by
  let m := prepared c.base 29 t
  have cur : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 29 + sign_extend (m := 64) (480#13) = sitePC c.base 149 := by
    change c.base + 116#64 + (480#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 5) (.Regidx 6)
    (480#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch35 (e : Boundary c p s) (l : Live c p s t 35) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 35 t
    (executeScalar (siteAt 35).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 53) else m) := by
  let m := prepared c.base 35 t
  have cur : m.regs.get? .PC = some (sitePC c.base 35) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 35 + sign_extend (m := 64) (72#13) = sitePC c.base 53 := by
    change c.base + 140#64 + (72#64) = c.base + 212#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 53) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 212 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (72#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch38 (e : Boundary c p s) (l : Live c p s t 38) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 38 t
    (executeScalar (siteAt 38).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 149) else m) := by
  let m := prepared c.base 38 t
  have cur : m.regs.get? .PC = some (sitePC c.base 38) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 38 + sign_extend (m := 64) (444#13) = sitePC c.base 149 := by
    change c.base + 152#64 + (444#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 5) (.Regidx 6)
    (444#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch51 (e : Boundary c p s) (l : Live c p s t 51) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 51 t
    (executeScalar (siteAt 51).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 44) else m) := by
  let m := prepared c.base 51 t
  have cur : m.regs.get? .PC = some (sitePC c.base 51) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 51 + sign_extend (m := 64) (8164#13) = sitePC c.base 44 := by
    change c.base + 204#64 + (18446744073709551588#64) = c.base + 176#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 44) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 176 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 5) (.Regidx 0)
    (8164#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch55 (e : Boundary c p s) (l : Live c p s t 55) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 55 t
    (executeScalar (siteAt 55).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 69) else m) := by
  let m := prepared c.base 55 t
  have cur : m.regs.get? .PC = some (sitePC c.base 55) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 55 + sign_extend (m := 64) (56#13) = sitePC c.base 69 := by
    change c.base + 220#64 + (56#64) = c.base + 276#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 69) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 276 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 6)
    (56#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch58 (e : Boundary c p s) (l : Live c p s t 58) {x y : Address}
    (left : t.regs.get? .x7 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 58 t
    (executeScalar (siteAt 58).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 149) else m) := by
  let m := prepared c.base 58 t
  have cur : m.regs.get? .PC = some (sitePC c.base 58) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 58 + sign_extend (m := 64) (364#13) = sitePC c.base 149 := by
    change c.base + 232#64 + (364#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 7) (.Regidx 6)
    (364#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch64 (e : Boundary c p s) (l : Live c p s t 64) {x y : Address}
    (left : t.regs.get? .x24 = some x) (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 64 t
    (executeScalar (siteAt 64).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 66) else m) := by
  let m := prepared c.base 64 t
  have cur : m.regs.get? .PC = some (sitePC c.base 64) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 64 + sign_extend (m := 64) (8#13) = sitePC c.base 66 := by
    change c.base + 256#64 + (8#64) = c.base + 264#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 66) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 264 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg24 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 24) (.Regidx 7)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch70 (e : Boundary c p s) (l : Live c p s t 70) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 70 t
    (executeScalar (siteAt 70).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 80) else m) := by
  let m := prepared c.base 70 t
  have cur : m.regs.get? .PC = some (sitePC c.base 70) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 70 + sign_extend (m := 64) (40#13) = sitePC c.base 80 := by
    change c.base + 280#64 + (40#64) = c.base + 320#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 80) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 320 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (40#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch72 (e : Boundary c p s) (l : Live c p s t 72) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 72 t
    (executeScalar (siteAt 72).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 80) else m) := by
  let m := prepared c.base 72 t
  have cur : m.regs.get? .PC = some (sitePC c.base 72) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 72 + sign_extend (m := 64) (32#13) = sitePC c.base 80 := by
    change c.base + 288#64 + (32#64) = c.base + 320#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 80) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 320 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 5) (.Regidx 0)
    (32#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch75 (e : Boundary c p s) (l : Live c p s t 75) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 75 t
    (executeScalar (siteAt 75).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 149) else m) := by
  let m := prepared c.base 75 t
  have cur : m.regs.get? .PC = some (sitePC c.base 75) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 75 + sign_extend (m := 64) (296#13) = sitePC c.base 149 := by
    change c.base + 300#64 + (296#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 5) (.Regidx 6)
    (296#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch81 (e : Boundary c p s) (l : Live c p s t 81) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 81 t
    (executeScalar (siteAt 81).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 149) else m) := by
  let m := prepared c.base 81 t
  have cur : m.regs.get? .PC = some (sitePC c.base 81) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 81 + sign_extend (m := 64) (272#13) = sitePC c.base 149 := by
    change c.base + 324#64 + (272#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (272#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch83 (e : Boundary c p s) (l : Live c p s t 83) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 83 t
    (executeScalar (siteAt 83).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 149) else m) := by
  let m := prepared c.base 83 t
  have cur : m.regs.get? .PC = some (sitePC c.base 83) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 83 + sign_extend (m := 64) (264#13) = sitePC c.base 149 := by
    change c.base + 332#64 + (264#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (264#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch104 (e : Boundary c p s) (l : Live c p s t 104) {x : Address}
    (left : t.regs.get? .x11 = some x) :
    let m := prepared c.base 104 t
    (executeScalar (siteAt 104).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 99) else m) := by
  let m := prepared c.base 104 t
  have cur : m.regs.get? .PC = some (sitePC c.base 104) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 104 + sign_extend (m := 64) (8172#13) = sitePC c.base 99 := by
    change c.base + 416#64 + (18446744073709551596#64) = c.base + 396#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 99) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 396 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg11 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 11) (.Regidx 0)
    (8172#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch112 (e : Boundary c p s) (l : Live c p s t 112) {x : Address}
    (left : t.regs.get? .x11 = some x) :
    let m := prepared c.base 112 t
    (executeScalar (siteAt 112).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 107) else m) := by
  let m := prepared c.base 112 t
  have cur : m.regs.get? .PC = some (sitePC c.base 112) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 112 + sign_extend (m := 64) (8172#13) = sitePC c.base 107 := by
    change c.base + 448#64 + (18446744073709551596#64) = c.base + 428#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 107) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 428 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg11 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 11) (.Regidx 0)
    (8172#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch114 (e : Boundary c p s) (l : Live c p s t 114) {x : Address}
    (left : t.regs.get? .x23 = some x) :
    let m := prepared c.base 114 t
    (executeScalar (siteAt 114).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 121) else m) := by
  let m := prepared c.base 114 t
  have cur : m.regs.get? .PC = some (sitePC c.base 114) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 114 + sign_extend (m := 64) (28#13) = sitePC c.base 121 := by
    change c.base + 456#64 + (28#64) = c.base + 484#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 121) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 484 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg23 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 23) (.Regidx 0)
    (28#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch116 (e : Boundary c p s) (l : Live c p s t 116) {x y : Address}
    (left : t.regs.get? .x23 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 116 t
    (executeScalar (siteAt 116).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 130) else m) := by
  let m := prepared c.base 116 t
  have cur : m.regs.get? .PC = some (sitePC c.base 116) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 116 + sign_extend (m := 64) (56#13) = sitePC c.base 130 := by
    change c.base + 464#64 + (56#64) = c.base + 520#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 130) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 520 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg23 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 23) (.Regidx 5)
    (56#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch118 (e : Boundary c p s) (l : Live c p s t 118) {x y : Address}
    (left : t.regs.get? .x23 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 118 t
    (executeScalar (siteAt 118).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 147) else m) := by
  let m := prepared c.base 118 t
  have cur : m.regs.get? .PC = some (sitePC c.base 118) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 118 + sign_extend (m := 64) (116#13) = sitePC c.base 147 := by
    change c.base + 472#64 + (116#64) = c.base + 588#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 147) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 588 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg23 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 23) (.Regidx 5)
    (116#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch127 (e : Boundary c p s) (l : Live c p s t 127) {x : Address}
    (left : t.regs.get? .x24 = some x) :
    let m := prepared c.base 127 t
    (executeScalar (siteAt 127).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 122) else m) := by
  let m := prepared c.base 127 t
  have cur : m.regs.get? .PC = some (sitePC c.base 127) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 127 + sign_extend (m := 64) (8172#13) = sitePC c.base 122 := by
    change c.base + 508#64 + (18446744073709551596#64) = c.base + 488#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 122) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 488 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg24 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 24) (.Regidx 0)
    (8172#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem jump33 (e : Boundary c p s) (l : Live c p s t 33) :
    InstructionEdge c 33 t (redirect c.base 33 86 t) ∧ Live c p s (redirect c.base 33 86 t) 86 := by
  let m := prepared c.base 33 t
  have cur : m.regs.get? .PC = some (sitePC c.base 33) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 33 + sign_extend (m := 64) (212#21) = sitePC c.base 86 := by
    change c.base + 132#64 + (212#64) = c.base + 344#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 86) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 344 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 33)
    (sequentialTarget c.base 33) _ (212#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump52 (e : Boundary c p s) (l : Live c p s t 52) :
    InstructionEdge c 52 t (redirect c.base 52 86 t) ∧ Live c p s (redirect c.base 52 86 t) 86 := by
  let m := prepared c.base 52 t
  have cur : m.regs.get? .PC = some (sitePC c.base 52) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 52 + sign_extend (m := 64) (136#21) = sitePC c.base 86 := by
    change c.base + 208#64 + (136#64) = c.base + 344#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 86) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 344 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 52)
    (sequentialTarget c.base 52) _ (136#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump68 (e : Boundary c p s) (l : Live c p s t 68) :
    InstructionEdge c 68 t (redirect c.base 68 86 t) ∧ Live c p s (redirect c.base 68 86 t) 86 := by
  let m := prepared c.base 68 t
  have cur : m.regs.get? .PC = some (sitePC c.base 68) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 68 + sign_extend (m := 64) (72#21) = sitePC c.base 86 := by
    change c.base + 272#64 + (72#64) = c.base + 344#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 86) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 344 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 68)
    (sequentialTarget c.base 68) _ (72#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump79 (e : Boundary c p s) (l : Live c p s t 79) :
    InstructionEdge c 79 t (redirect c.base 79 86 t) ∧ Live c p s (redirect c.base 79 86 t) 86 := by
  let m := prepared c.base 79 t
  have cur : m.regs.get? .PC = some (sitePC c.base 79) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 79 + sign_extend (m := 64) (28#21) = sitePC c.base 86 := by
    change c.base + 316#64 + (28#64) = c.base + 344#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 86) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 344 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 79)
    (sequentialTarget c.base 79) _ (28#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump85 (e : Boundary c p s) (l : Live c p s t 85) :
    InstructionEdge c 85 t (redirect c.base 85 149 t) ∧ Live c p s (redirect c.base 85 149 t) 149 := by
  let m := prepared c.base 85 t
  have cur : m.regs.get? .PC = some (sitePC c.base 85) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 85 + sign_extend (m := 64) (256#21) = sitePC c.base 149 := by
    change c.base + 340#64 + (256#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 85)
    (sequentialTarget c.base 85) _ (256#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump120 (e : Boundary c p s) (l : Live c p s t 120) :
    InstructionEdge c 120 t (redirect c.base 120 149 t) ∧ Live c p s (redirect c.base 120 149 t) 149 := by
  let m := prepared c.base 120 t
  have cur : m.regs.get? .PC = some (sitePC c.base 120) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 120 + sign_extend (m := 64) (116#21) = sitePC c.base 149 := by
    change c.base + 480#64 + (116#64) = c.base + 596#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 149) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 596 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 120)
    (sequentialTarget c.base 120) _ (116#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump129 (e : Boundary c p s) (l : Live c p s t 129) :
    InstructionEdge c 129 t (redirect c.base 129 53 t) ∧ Live c p s (redirect c.base 129 53 t) 53 := by
  let m := prepared c.base 129 t
  have cur : m.regs.get? .PC = some (sitePC c.base 129) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 129 + sign_extend (m := 64) (2096848#21) = sitePC c.base 53 := by
    change c.base + 516#64 + (18446744073709551312#64) = c.base + 212#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 53) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 212 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 129)
    (sequentialTarget c.base 129) _ (2096848#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump146 (e : Boundary c p s) (l : Live c p s t 146) :
    InstructionEdge c 146 t (redirect c.base 146 53 t) ∧ Live c p s (redirect c.base 146 53 t) 53 := by
  let m := prepared c.base 146 t
  have cur : m.regs.get? .PC = some (sitePC c.base 146) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 146 + sign_extend (m := 64) (2096780#21) = sitePC c.base 53 := by
    change c.base + 584#64 + (18446744073709551244#64) = c.base + 212#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 53) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 212 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 146)
    (sequentialTarget c.base 146) _ (2096780#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump148 (e : Boundary c p s) (l : Live c p s t 148) :
    InstructionEdge c 148 t (redirect c.base 148 80 t) ∧ Live c p s (redirect c.base 148 80 t) 80 := by
  let m := prepared c.base 148 t
  have cur : m.regs.get? .PC = some (sitePC c.base 148) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 148 + sign_extend (m := 64) (2096880#21) = sitePC c.base 80 := by
    change c.base + 592#64 + (18446744073709551344#64) = c.base + 320#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 80) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 320 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 148)
    (sequentialTarget c.base 148) _ (2096880#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



end Libp2p.MplexEmit.RISCV64
