import Proofs.SlotRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.QOpenedRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.QOpened.RISCV64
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
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 11 t
    (executeScalar (siteAt 11).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 43) else m) := by
  let m := prepared c.base 11 t
  have cur : m.regs.get? .PC = some (sitePC c.base 11) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 11 + sign_extend (m := 64) (128#13) = sitePC c.base 43 := by
    change c.base + 44#64 + (128#64) = c.base + 172#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 43) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 172 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 0)
    (128#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch17 (e : Boundary c p s) (l : Live c p s t 17) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 17 t
    (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 65) else m) := by
  let m := prepared c.base 17 t
  have cur : m.regs.get? .PC = some (sitePC c.base 17) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (192#13) = sitePC c.base 65 := by
    change c.base + 68#64 + (192#64) = c.base + 260#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 65) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 14) (.Regidx 0)
    (192#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 65) else m) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (176#13) = sitePC c.base 65 := by
    change c.base + 84#64 + (176#64) = c.base + 260#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 65) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 13) (.Regidx 0)
    (176#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch30 (e : Boundary c p s) (l : Live c p s t 30) {x : Address}
    (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 30 t
    (executeScalar (siteAt 30).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 65) else m) := by
  let m := prepared c.base 30 t
  have cur : m.regs.get? .PC = some (sitePC c.base 30) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 30 + sign_extend (m := 64) (140#13) = sitePC c.base 65 := by
    change c.base + 120#64 + (140#64) = c.base + 260#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 65) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 15) (.Regidx 0)
    (140#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch34 (e : Boundary c p s) (l : Live c p s t 34) {x y : Address}
    (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 34 t
    (executeScalar (siteAt 34).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 65) else m) := by
  let m := prepared c.base 34 t
  have cur : m.regs.get? .PC = some (sitePC c.base 34) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 34 + sign_extend (m := 64) (124#13) = sitePC c.base 65 := by
    change c.base + 136#64 + (124#64) = c.base + 260#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 65) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 15) (.Regidx 16)
    (124#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch36 (e : Boundary c p s) (l : Live c p s t 36) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 36 t
    (executeScalar (siteAt 36).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 73) else m) := by
  let m := prepared c.base 36 t
  have cur : m.regs.get? .PC = some (sitePC c.base 36) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 36 + sign_extend (m := 64) (148#13) = sitePC c.base 73 := by
    change c.base + 144#64 + (148#64) = c.base + 292#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 73) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 292 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 14) (.Regidx 0)
    (148#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem jump42 (e : Boundary c p s) (l : Live c p s t 42) :
    Edge c 42 t (redirect c.base 42 76 t) ∧ Live c p s (redirect c.base 42 76 t) 76 := by
  let m := prepared c.base 42 t
  have cur : m.regs.get? .PC = some (sitePC c.base 42) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 42 + sign_extend (m := 64) (136#21) = sitePC c.base 76 := by
    change c.base + 168#64 + (136#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 42)
    (sequentialTarget c.base 42) _ (136#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem branch47 (e : Boundary c p s) (l : Live c p s t 47) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 47 t
    (executeScalar (siteAt 47).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 65) else m) := by
  let m := prepared c.base 47 t
  have cur : m.regs.get? .PC = some (sitePC c.base 47) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 47 + sign_extend (m := 64) (72#13) = sitePC c.base 65 := by
    change c.base + 188#64 + (72#64) = c.base + 260#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 65) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 14) (.Regidx 0)
    (72#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch53 (e : Boundary c p s) (l : Live c p s t 53) {x y : Address}
    (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 53 t
    (executeScalar (siteAt 53).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 65) else m) := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (48#13) = sitePC c.base 65 := by
    change c.base + 212#64 + (48#64) = c.base + 260#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 65) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 15) (.Regidx 16)
    (48#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch55 (e : Boundary c p s) (l : Live c p s t 55) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 55 t
    (executeScalar (siteAt 55).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 55 t
  have cur : m.regs.get? .PC = some (sitePC c.base 55) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 55 + sign_extend (m := 64) (84#13) = sitePC c.base 76 := by
    change c.base + 220#64 + (84#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 14) (.Regidx 0)
    (84#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch63 (e : Boundary c p s) (l : Live c p s t 63) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 63 t
    (executeScalar (siteAt 63).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 65) else m) := by
  let m := prepared c.base 63 t
  have cur : m.regs.get? .PC = some (sitePC c.base 63) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 63 + sign_extend (m := 64) (8#13) = sitePC c.base 65 := by
    change c.base + 252#64 + (8#64) = c.base + 260#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 65) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 14) (.Regidx 0)
    (8#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem jump64 (e : Boundary c p s) (l : Live c p s t 64) :
    Edge c 64 t (redirect c.base 64 73 t) ∧ Live c p s (redirect c.base 64 73 t) 73 := by
  let m := prepared c.base 64 t
  have cur : m.regs.get? .PC = some (sitePC c.base 64) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 64 + sign_extend (m := 64) (36#21) = sitePC c.base 73 := by
    change c.base + 256#64 + (36#64) = c.base + 292#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 73) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 292 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 64)
    (sequentialTarget c.base 64) _ (36#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem branch66 (e : Boundary c p s) (l : Live c p s t 66) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 66 t
    (executeScalar (siteAt 66).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 66 t
  have cur : m.regs.get? .PC = some (sitePC c.base 66) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 66 + sign_extend (m := 64) (40#13) = sitePC c.base 76 := by
    change c.base + 264#64 + (40#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 14) (.Regidx 0)
    (40#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem jump72 (e : Boundary c p s) (l : Live c p s t 72) :
    Edge c 72 t (redirect c.base 72 76 t) ∧ Live c p s (redirect c.base 72 76 t) 76 := by
  let m := prepared c.base 72 t
  have cur : m.regs.get? .PC = some (sitePC c.base 72) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 72 + sign_extend (m := 64) (16#21) = sitePC c.base 76 := by
    change c.base + 288#64 + (16#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 72)
    (sequentialTarget c.base 72) _ (16#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)


end Libp2p.QOpened.RISCV64
