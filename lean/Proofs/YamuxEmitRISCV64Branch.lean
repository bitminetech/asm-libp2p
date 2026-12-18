import Proofs.SlotRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.YamuxEmitRISCV64Link
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.YamuxEmit.RISCV64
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

theorem branch28 (e : Boundary c p s) (l : Live c p s t 28) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 28 t
    (executeScalar (siteAt 28).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 77) else m) := by
  let m := prepared c.base 28 t
  have cur : m.regs.get? .PC = some (sitePC c.base 28) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 28 + sign_extend (m := 64) (196#13) = sitePC c.base 77 := by
    change c.base + 112#64 + (196#64) = c.base + 308#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 77) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 308 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (196#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch31 (e : Boundary c p s) (l : Live c p s t 31) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 31 t
    (executeScalar (siteAt 31).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 318) else m) := by
  let m := prepared c.base 31 t
  have cur : m.regs.get? .PC = some (sitePC c.base 31) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 31 + sign_extend (m := 64) (1148#13) = sitePC c.base 318 := by
    change c.base + 124#64 + (1148#64) = c.base + 1272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 318) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 5) (.Regidx 6)
    (1148#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch78 (e : Boundary c p s) (l : Live c p s t 78) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 78 t
    (executeScalar (siteAt 78).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 135) else m) := by
  let m := prepared c.base 78 t
  have cur : m.regs.get? .PC = some (sitePC c.base 78) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 78 + sign_extend (m := 64) (228#13) = sitePC c.base 135 := by
    change c.base + 312#64 + (228#64) = c.base + 540#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 135) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 540 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (228#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch81 (e : Boundary c p s) (l : Live c p s t 81) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 81 t
    (executeScalar (siteAt 81).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 318) else m) := by
  let m := prepared c.base 81 t
  have cur : m.regs.get? .PC = some (sitePC c.base 81) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 81 + sign_extend (m := 64) (948#13) = sitePC c.base 318 := by
    change c.base + 324#64 + (948#64) = c.base + 1272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 318) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 5) (.Regidx 6)
    (948#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch85 (e : Boundary c p s) (l : Live c p s t 85) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 85 t
    (executeScalar (siteAt 85).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 87) else m) := by
  let m := prepared c.base 85 t
  have cur : m.regs.get? .PC = some (sitePC c.base 85) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 85 + sign_extend (m := 64) (8#13) = sitePC c.base 87 := by
    change c.base + 340#64 + (8#64) = c.base + 348#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 87) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 348 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (8#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch130 (e : Boundary c p s) (l : Live c p s t 130) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 130 t
    (executeScalar (siteAt 130).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 134) else m) := by
  let m := prepared c.base 130 t
  have cur : m.regs.get? .PC = some (sitePC c.base 130) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 130 + sign_extend (m := 64) (16#13) = sitePC c.base 134 := by
    change c.base + 520#64 + (16#64) = c.base + 536#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 134) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 536 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (16#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch137 (e : Boundary c p s) (l : Live c p s t 137) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 137 t
    (executeScalar (siteAt 137).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 189) else m) := by
  let m := prepared c.base 137 t
  have cur : m.regs.get? .PC = some (sitePC c.base 137) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 137 + sign_extend (m := 64) (208#13) = sitePC c.base 189 := by
    change c.base + 548#64 + (208#64) = c.base + 756#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 189) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 756 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 5) (.Regidx 6)
    (208#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch140 (e : Boundary c p s) (l : Live c p s t 140) {x y : Address}
    (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 140 t
    (executeScalar (siteAt 140).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 318) else m) := by
  let m := prepared c.base 140 t
  have cur : m.regs.get? .PC = some (sitePC c.base 140) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 140 + sign_extend (m := 64) (712#13) = sitePC c.base 318 := by
    change c.base + 560#64 + (712#64) = c.base + 1272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 318) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 6) (.Regidx 7)
    (712#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch191 (e : Boundary c p s) (l : Live c p s t 191) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 191 t
    (executeScalar (siteAt 191).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 263) else m) := by
  let m := prepared c.base 191 t
  have cur : m.regs.get? .PC = some (sitePC c.base 191) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 191 + sign_extend (m := 64) (288#13) = sitePC c.base 263 := by
    change c.base + 764#64 + (288#64) = c.base + 1052#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 263) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1052 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 6)
    (288#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch193 (e : Boundary c p s) (l : Live c p s t 193) {x : Address}
    (left : t.regs.get? .x6 = some x) :
    let m := prepared c.base 193 t
    (executeScalar (siteAt 193).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 318) else m) := by
  let m := prepared c.base 193 t
  have cur : m.regs.get? .PC = some (sitePC c.base 193) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 193 + sign_extend (m := 64) (500#13) = sitePC c.base 318 := by
    change c.base + 772#64 + (500#64) = c.base + 1272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 318) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 6) (.Regidx 0)
    (500#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch196 (e : Boundary c p s) (l : Live c p s t 196) {x y : Address}
    (left : t.regs.get? .x7 = some x) (right : t.regs.get? .x28 = some y) :
    let m := prepared c.base 196 t
    (executeScalar (siteAt 196).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 318) else m) := by
  let m := prepared c.base 196 t
  have cur : m.regs.get? .PC = some (sitePC c.base 196) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 196 + sign_extend (m := 64) (488#13) = sitePC c.base 318 := by
    change c.base + 784#64 + (488#64) = c.base + 1272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 318) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg28 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 7) (.Regidx 28)
    (488#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch199 (e : Boundary c p s) (l : Live c p s t 199) {x y : Address}
    (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 199 t
    (executeScalar (siteAt 199).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 201) else m) := by
  let m := prepared c.base 199 t
  have cur : m.regs.get? .PC = some (sitePC c.base 199) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 199 + sign_extend (m := 64) (8#13) = sitePC c.base 201 := by
    change c.base + 796#64 + (8#64) = c.base + 804#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 201) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 804 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 6) (.Regidx 7)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch264 (e : Boundary c p s) (l : Live c p s t 264) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 264 t
    (executeScalar (siteAt 264).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 314) else m) := by
  let m := prepared c.base 264 t
  have cur : m.regs.get? .PC = some (sitePC c.base 264) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 264 + sign_extend (m := 64) (200#13) = sitePC c.base 314 := by
    change c.base + 1056#64 + (200#64) = c.base + 1256#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 314) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1256 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 5) (.Regidx 0)
    (200#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch266 (e : Boundary c p s) (l : Live c p s t 266) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 266 t
    (executeScalar (siteAt 266).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 314) else m) := by
  let m := prepared c.base 266 t
  have cur : m.regs.get? .PC = some (sitePC c.base 266) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 266 + sign_extend (m := 64) (192#13) = sitePC c.base 314 := by
    change c.base + 1064#64 + (192#64) = c.base + 1256#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 314) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1256 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 5) (.Regidx 0)
    (192#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch269 (e : Boundary c p s) (l : Live c p s t 269) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 269 t
    (executeScalar (siteAt 269).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 318) else m) := by
  let m := prepared c.base 269 t
  have cur : m.regs.get? .PC = some (sitePC c.base 269) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 269 + sign_extend (m := 64) (196#13) = sitePC c.base 318 := by
    change c.base + 1076#64 + (196#64) = c.base + 1272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 318) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 5) (.Regidx 6)
    (196#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch316 (e : Boundary c p s) (l : Live c p s t 316) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 316 t
    (executeScalar (siteAt 316).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 318) else m) := by
  let m := prepared c.base 316 t
  have cur : m.regs.get? .PC = some (sitePC c.base 316) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 316 + sign_extend (m := 64) (8#13) = sitePC c.base 318 := by
    change c.base + 1264#64 + (8#64) = c.base + 1272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 318) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 5) (.Regidx 6)
    (8#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem jump76 (e : Boundary c p s) (l : Live c p s t 76) :
    InstructionEdge c 76 t (redirect c.base 76 318 t) ∧ Live c p s (redirect c.base 76 318 t) 318 := by
  let m := prepared c.base 76 t
  have cur : m.regs.get? .PC = some (sitePC c.base 76) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 76 + sign_extend (m := 64) (968#21) = sitePC c.base 318 := by
    change c.base + 304#64 + (968#64) = c.base + 1272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 318) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 1272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 76)
    (sequentialTarget c.base 76) _ (968#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump262 (e : Boundary c p s) (l : Live c p s t 262) :
    InstructionEdge c 262 t (redirect c.base 262 189 t) ∧ Live c p s (redirect c.base 262 189 t) 189 := by
  let m := prepared c.base 262 t
  have cur : m.regs.get? .PC = some (sitePC c.base 262) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 262 + sign_extend (m := 64) (2096860#21) = sitePC c.base 189 := by
    change c.base + 1048#64 + (18446744073709551324#64) = c.base + 756#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 189) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 756 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 262)
    (sequentialTarget c.base 262) _ (2096860#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

end Libp2p.YamuxEmit.RISCV64
