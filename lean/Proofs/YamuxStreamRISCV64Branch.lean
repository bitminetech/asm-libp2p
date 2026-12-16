import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.YamuxStreamRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.YamuxStream.RISCV64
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

variable {i j : Fin 66}

theorem branch19 (e : Boundary c p s) (l : Live c p s t 19) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 19 t
    (executeScalar (siteAt 19).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 26) else m) := by
  let m := prepared c.base 19 t
  have cur : m.regs.get? .PC = some (sitePC c.base 19) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 19 + sign_extend (m := 64) (28#13) = sitePC c.base 26 := by
    change c.base + 76#64 + (28#64) = c.base + 104#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 26) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 104 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) true x 0#64 _ _ (28#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch20 (e : Boundary c p s) (l : Live c p s t 20) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 20 t
    (executeScalar (siteAt 20).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 62) else m) := by
  let m := prepared c.base 20 t
  have cur : m.regs.get? .PC = some (sitePC c.base 20) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 20 + sign_extend (m := 64) (168#13) = sitePC c.base 62 := by
    change c.base + 80#64 + (168#64) = c.base + 248#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 62) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 248 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 13) (.Regidx 0)
    (168#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch26 (e : Boundary c p s) (l : Live c p s t 26) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 26 t
    (executeScalar (siteAt 26).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 60) else m) := by
  let m := prepared c.base 26 t
  have cur : m.regs.get? .PC = some (sitePC c.base 26) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 26 + sign_extend (m := 64) (136#13) = sitePC c.base 60 := by
    change c.base + 104#64 + (136#64) = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  exact KeepOutbound.RISCV64.execute_bne m _ _ _ (.Regidx 13) (.Regidx 0)
    (136#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch32 (e : Boundary c p s) (l : Live c p s t 32) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 32 t
    (executeScalar (siteAt 32).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 60) else m) := by
  let m := prepared c.base 32 t
  have cur : m.regs.get? .PC = some (sitePC c.base 32) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 32 + sign_extend (m := 64) (112#13) = sitePC c.base 60 := by
    change c.base + 128#64 + (112#64) = c.base + 240#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 60) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 240 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) true x 0#64 _ _ (112#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch35 (e : Boundary c p s) (l : Live c p s t 35) {x : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x15 = some 256#64) :
    let m := prepared c.base 35 t
    (executeScalar (siteAt 35).scalar).run m = .ok (.Retire_Success ())
      (if 256 ≤ x.toNat then put m .nextPC (sitePC c.base 55) else m) := by
  let m := prepared c.base 35 t
  have cur : m.regs.get? .PC = some (sitePC c.base 35) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 35 + sign_extend (m := 64) (80#13) = sitePC c.base 55 := by
    change c.base + 140#64 + (80#64) = c.base + 220#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 55) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 220 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ (.Regidx 14) (.Regidx 15)
    (80#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch46 (e : Boundary c p s) (l : Live c p s t 46) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 46 t
    (executeScalar (siteAt 46).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 55) else m) := by
  let m := prepared c.base 46 t
  have cur : m.regs.get? .PC = some (sitePC c.base 46) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 46 + sign_extend (m := 64) (36#13) = sitePC c.base 55 := by
    change c.base + 184#64 + (36#64) = c.base + 220#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 55) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 220 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 13) (.Regidx 0) true x 0#64 _ _ (36#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex


theorem jump25 (e : Boundary c p s) (l : Live c p s t 25) :
    Edge c 25 t (redirect c.base 25 62 t) ∧ Live c p s (redirect c.base 25 62 t) 62 := by
  let m := prepared c.base 25 t
  have cur : m.regs.get? .PC = some (sitePC c.base 25) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (148#21) = sitePC c.base 62 := by
    change c.base + 100#64 + (148#64) = c.base + 248#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 62) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 248 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 25)
    (sequentialTarget c.base 25) _ (148#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump54 (e : Boundary c p s) (l : Live c p s t 54) :
    Edge c 54 t (redirect c.base 54 62 t) ∧ Live c p s (redirect c.base 54 62 t) 62 := by
  let m := prepared c.base 54 t
  have cur : m.regs.get? .PC = some (sitePC c.base 54) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 54 + sign_extend (m := 64) (32#21) = sitePC c.base 62 := by
    change c.base + 216#64 + (32#64) = c.base + 248#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 62) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 248 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 54)
    (sequentialTarget c.base 54) _ (32#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

theorem jump59 (e : Boundary c p s) (l : Live c p s t 59) :
    Edge c 59 t (redirect c.base 59 62 t) ∧ Live c p s (redirect c.base 59 62 t) 62 := by
  let m := prepared c.base 59 t
  have cur : m.regs.get? .PC = some (sitePC c.base 59) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 59 + sign_extend (m := 64) (12#21) = sitePC c.base 62 := by
    change c.base + 236#64 + (12#64) = c.base + 248#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 62) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 248 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have profile := e.profile _ prep
  exact l.taken e (VarintLength.RISCV64.execute_relative_jump m (sitePC c.base 59)
    (sequentialTarget c.base 59) _ (12#21) cur (read_put _ _ _) dest aligned ⟨profile.1,profile.2⟩)

end Libp2p.YamuxStream.RISCV64
