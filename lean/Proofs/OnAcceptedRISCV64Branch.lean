import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnAcceptedRISCV64Transfer
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.OnAccepted.RISCV64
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

variable {i j : Fin 72}

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) {x : Address}
    (left : t.regs.get? .x13 = some x) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 31) else m) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (40#13) = sitePC c.base 31 := by
    change c.base + 84#64 + (40#64) = c.base + 124#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 31) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 124 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 13) (.Regidx 0) false x 0#64 _ _ (40#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch23 (e : Boundary c p s) (l : Live c p s t 23) {x y : Address}
    (left : t.regs.get? .x16 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 23 t
    (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 68) else m) := by
  let m := prepared c.base 23 t
  have cur : m.regs.get? .PC = some (sitePC c.base 23) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (180#13) = sitePC c.base 68 := by
    change c.base + 92#64 + (180#64) = c.base + 272#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 68) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 16) (.Regidx 5)
    (180#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch46 (e : Boundary c p s) (l : Live c p s t 46) {x y : Address}
    (left : t.regs.get? .x16 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 46 t
    (executeScalar (siteAt 46).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 66) else m) := by
  let m := prepared c.base 46 t
  have cur : m.regs.get? .PC = some (sitePC c.base 46) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 46 + sign_extend (m := 64) (80#13) = sitePC c.base 66 := by
    change c.base + 184#64 + (80#64) = c.base + 264#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 66) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 264 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ _ _ (.Regidx 16) (.Regidx 5)
    (80#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump30 (e : Boundary c p s) (l : Live c p s t 30) :
    (executeScalar (siteAt 30).scalar).run (prepared c.base 30 t) = .ok (.Retire_Success ())
      (put (prepared c.base 30 t) .nextPC (sitePC c.base 68)) := by
  have cur : (prepared c.base 30 t).regs.get? .PC = some (sitePC c.base 30) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 30 + sign_extend (m := 64) (152#21) = sitePC c.base 68 := by
    change c.base + 120#64 + (152#64) = c.base + 272#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (152#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump65 (e : Boundary c p s) (l : Live c p s t 65) :
    (executeScalar (siteAt 65).scalar).run (prepared c.base 65 t) = .ok (.Retire_Success ())
      (put (prepared c.base 65 t) .nextPC (sitePC c.base 68)) := by
  have cur : (prepared c.base 65 t).regs.get? .PC = some (sitePC c.base 65) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 65 + sign_extend (m := 64) (12#21) = sitePC c.base 68 := by
    change c.base + 260#64 + (12#64) = c.base + 272#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (12#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 272 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


end Libp2p.OnAccepted.RISCV64
