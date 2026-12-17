import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnDialRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.OnDial.RISCV64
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

variable {i j : Fin 98}

theorem branch24 (e : Boundary c p s) (l : Live c p s t 24) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 24 t
    (executeScalar (siteAt 24).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 36) else m) := by
  let m := prepared c.base 24 t
  have cur : m.regs.get? .PC = some (sitePC c.base 24) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 24 + sign_extend (m := 64) (48#13) = sitePC c.base 36 := by
    change c.base + 96#64 + (48#64) = c.base + 144#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 36) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 144 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 13) (.Regidx 0) false x 0#64 _ _ (48#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch48 (e : Boundary c p s) (l : Live c p s t 48) {x : Address}
    (left : t.regs.get? .x17 = some x) :
    let m := prepared c.base 48 t
    (executeScalar (siteAt 48).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 55) else m) := by
  let m := prepared c.base 48 t
  have cur : m.regs.get? .PC = some (sitePC c.base 48) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 48 + sign_extend (m := 64) (28#13) = sitePC c.base 55 := by
    change c.base + 192#64 + (28#64) = c.base + 220#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 55) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 220 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 0) true x 0#64 _ _ (28#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch56 (e : Boundary c p s) (l : Live c p s t 56) {x : Address}
    (left : t.regs.get? .x6 = some x) :
    let m := prepared c.base 56 t
    (executeScalar (siteAt 56).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 63) else m) := by
  let m := prepared c.base 56 t
  have cur : m.regs.get? .PC = some (sitePC c.base 56) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 56 + sign_extend (m := 64) (28#13) = sitePC c.base 63 := by
    change c.base + 224#64 + (28#64) = c.base + 252#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 63) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 252 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 6) (.Regidx 0) true x 0#64 _ _ (28#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch26 (e : Boundary c p s) (l : Live c p s t 26) {x y : Address}
    (left : t.regs.get? .x16 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 26 t
    (executeScalar (siteAt 26).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 94) else m) := by
  let m := prepared c.base 26 t
  have cur : m.regs.get? .PC = some (sitePC c.base 26) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 26 + sign_extend (m := 64) (272#13) = sitePC c.base 94 := by
    change c.base + 104#64 + (272#64) = c.base + 376#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 94) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 376 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 16) (.Regidx 5)
    (272#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch65 (e : Boundary c p s) (l : Live c p s t 65) {x y : Address}
    (left : t.regs.get? .x16 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 65 t
    (executeScalar (siteAt 65).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 92) else m) := by
  let m := prepared c.base 65 t
  have cur : m.regs.get? .PC = some (sitePC c.base 65) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 65 + sign_extend (m := 64) (108#13) = sitePC c.base 92 := by
    change c.base + 260#64 + (108#64) = c.base + 368#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 92) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 368 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 16) (.Regidx 5)
    (108#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump35 (e : Boundary c p s) (l : Live c p s t 35) :
    (executeScalar (siteAt 35).scalar).run (prepared c.base 35 t) = .ok (.Retire_Success ())
      (put (prepared c.base 35 t) .nextPC (sitePC c.base 94)) := by
  have cur : (prepared c.base 35 t).regs.get? .PC = some (sitePC c.base 35) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 35 + sign_extend (m := 64) (236#21) = sitePC c.base 94 := by
    change c.base + 140#64 + (236#64) = c.base + 376#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (236#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 376 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump54 (e : Boundary c p s) (l : Live c p s t 54) :
    (executeScalar (siteAt 54).scalar).run (prepared c.base 54 t) = .ok (.Retire_Success ())
      (put (prepared c.base 54 t) .nextPC (sitePC c.base 48)) := by
  have cur : (prepared c.base 54 t).regs.get? .PC = some (sitePC c.base 54) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 54 + sign_extend (m := 64) (2097128#21) = sitePC c.base 48 := by
    change c.base + 216#64 + (18446744073709551592#64) = c.base + 192#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2097128#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 192 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump62 (e : Boundary c p s) (l : Live c p s t 62) :
    (executeScalar (siteAt 62).scalar).run (prepared c.base 62 t) = .ok (.Retire_Success ())
      (put (prepared c.base 62 t) .nextPC (sitePC c.base 94)) := by
  have cur : (prepared c.base 62 t).regs.get? .PC = some (sitePC c.base 62) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 62 + sign_extend (m := 64) (128#21) = sitePC c.base 94 := by
    change c.base + 248#64 + (128#64) = c.base + 376#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (128#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 376 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump91 (e : Boundary c p s) (l : Live c p s t 91) :
    (executeScalar (siteAt 91).scalar).run (prepared c.base 91 t) = .ok (.Retire_Success ())
      (put (prepared c.base 91 t) .nextPC (sitePC c.base 94)) := by
  have cur : (prepared c.base 91 t).regs.get? .PC = some (sitePC c.base 91) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 91 + sign_extend (m := 64) (12#21) = sitePC c.base 94 := by
    change c.base + 364#64 + (12#64) = c.base + 376#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (12#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 376 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


end Libp2p.OnDial.RISCV64
