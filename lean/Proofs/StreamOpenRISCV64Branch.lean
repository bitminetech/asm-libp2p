import Proofs.SlotRISCV64Steps
import Proofs.GossipOutReadyRISCV64Flags
import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.StreamOpenRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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
    (left : t.regs.get? .x16 = some x) :
    let m := prepared c.base 11 t
    (executeScalar (siteAt 11).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 19) else m) := by
  let m := prepared c.base 11 t
  have cur : m.regs.get? .PC = some (sitePC c.base 11) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 11 + sign_extend (m := 64) (32#13) = sitePC c.base 19 := by
    change c.base + 44#64 + (32#64) = c.base + 76#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 19) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 76 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 16) (.Regidx 0)
    (32#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address}
    (left : t.regs.get? .x17 = some x) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 17) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (8#13) = sitePC c.base 17 := by
    change c.base + 60#64 + (8#64) = c.base + 68#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 17) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 68 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 17) (.Regidx 0)
    (8#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch26 (e : Boundary c p s) (l : Live c p s t 26) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 26 t
    (executeScalar (siteAt 26).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 101) else m) := by
  let m := prepared c.base 26 t
  have cur : m.regs.get? .PC = some (sitePC c.base 26) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 26 + sign_extend (m := 64) (300#13) = sitePC c.base 101 := by
    change c.base + 104#64 + (300#64) = c.base + 404#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 101) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 404 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 13) (.Regidx 0)
    (300#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch47 (e : Boundary c p s) (l : Live c p s t 47) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 47 t
    (executeScalar (siteAt 47).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 54) else m) := by
  let m := prepared c.base 47 t
  have cur : m.regs.get? .PC = some (sitePC c.base 47) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 47 + sign_extend (m := 64) (28#13) = sitePC c.base 54 := by
    change c.base + 188#64 + (28#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 10) (.Regidx 0)
    (28#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch51 (e : Boundary c p s) (l : Live c p s t 51) {x : Address}
    (left : t.regs.get? .x10 = some x) :
    let m := prepared c.base 51 t
    (executeScalar (siteAt 51).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 54) else m) := by
  let m := prepared c.base 51 t
  have cur : m.regs.get? .PC = some (sitePC c.base 51) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 51 + sign_extend (m := 64) (12#13) = sitePC c.base 54 := by
    change c.base + 204#64 + (12#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg10 m _ ((prepare_read (by decide)).trans left)
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 10) (.Regidx 0)
    (12#13) _ cur lhs rfl dest aligned (e.profile _ prep).1

theorem branch91 (e : Boundary c p s) (l : Live c p s t 91) {x y : Address}
    (left : t.regs.get? .x15 = some x) (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 91 t
    (executeScalar (siteAt 91).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 97) else m) := by
  let m := prepared c.base 91 t
  have cur : m.regs.get? .PC = some (sitePC c.base 91) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 91 + sign_extend (m := 64) (24#13) = sitePC c.base 97 := by
    change c.base + 364#64 + (24#64) = c.base + 388#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 97) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 388 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_beq m _ _ _ (.Regidx 15) (.Regidx 16)
    (24#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem jump53 (e : Boundary c p s) (l : Live c p s t 53) :
    Edge c 53 t (redirect c.base 53 106 t) ∧ Live c p s (redirect c.base 53 106 t) 106 := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (212#21) = sitePC c.base 106 := by
    change c.base + 212#64 + (212#64) = c.base + 424#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 106) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 424 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 53)
    (sequentialTarget c.base 53) _ (212#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)



theorem jump100 (e : Boundary c p s) (l : Live c p s t 100) :
    Edge c 100 t (redirect c.base 100 105 t) ∧ Live c p s (redirect c.base 100 105 t) 105 := by
  let m := prepared c.base 100 t
  have cur : m.regs.get? .PC = some (sitePC c.base 100) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 100 + sign_extend (m := 64) (20#21) = sitePC c.base 105 := by
    change c.base + 400#64 + (20#64) = c.base + 420#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 105) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 420 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 100)
    (sequentialTarget c.base 100) _ (20#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)




end Libp2p.StreamOpen.RISCV64
