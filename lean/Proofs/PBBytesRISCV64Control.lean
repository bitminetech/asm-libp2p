import Proofs.HeapFreeRISCV64Scalar
import Proofs.BehaviourPenaltyRISCV64Retire
import Proofs.PBBytesRISCV64Ready
noncomputable section
namespace Libp2p.PBBytes.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


open VarintLength.RISCV64 (patchByte)
open MsPut.RISCV64 (writeByte)
theorem branch9 (e : Boundary c p s) (l : Live c p s t 9) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 9 t
    (executeScalar (siteAt 9).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 15) else m) := by
  let m := prepared c.base 9 t
  have cur : m.regs.get? .PC = some (sitePC c.base 9) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 9 + sign_extend (m := 64) (24#13) = sitePC c.base 15 := by
    change c.base + 36#64 + (24#64) = c.base + 60#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 15) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 60 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 15) (.Regidx 17) 24 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch18 (e : Boundary c p s) (l : Live c p s t 18) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 18 t
    (executeScalar (siteAt 18).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 24) else m) := by
  let m := prepared c.base 18 t
  have cur : m.regs.get? .PC = some (sitePC c.base 18) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 18 + sign_extend (m := 64) (24#13) = sitePC c.base 24 := by
    change c.base + 72#64 + (24#64) = c.base + 96#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 24) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 96 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 15) (.Regidx 17) 24 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch27 (e : Boundary c p s) (l : Live c p s t 27) {x : Address} (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 27 t
    (executeScalar (siteAt 27).scalar).run m = .ok (.Retire_Success ())
      (if x = 0 then put m .nextPC (sitePC c.base 34) else m) := by
  let m := prepared c.base 27 t
  have cur : m.regs.get? .PC = some (sitePC c.base 27) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 27 + sign_extend (m := 64) (28#13) = sitePC c.base 34 := by
    change c.base + 108#64 + (28#64) = c.base + 136#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 34) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 136 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 0) true x 0 _ _ (28#13)
    cur lhs rfl dest aligned (e.profile _ prep).1
  by_cases test : x = 0 <;> simpa [test] using ex

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump14 (e : Boundary c p s) (l : Live c p s t 14) :
    (executeScalar (siteAt 14).scalar).run (prepared c.base 14 t) = .ok (.Retire_Success ())
      (put (prepared c.base 14 t) .nextPC (sitePC c.base 9)) := by
  have cur : (prepared c.base 14 t).regs.get? .PC = some (sitePC c.base 14) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 14 + sign_extend (m := 64) (-20#21) = sitePC c.base 9 := by
    change c.base + 56#64 + (-20#64) = c.base + 36#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-20#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 36 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump23 (e : Boundary c p s) (l : Live c p s t 23) :
    (executeScalar (siteAt 23).scalar).run (prepared c.base 23 t) = .ok (.Retire_Success ())
      (put (prepared c.base 23 t) .nextPC (sitePC c.base 18)) := by
  have cur : (prepared c.base 23 t).regs.get? .PC = some (sitePC c.base 23) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (-20#21) = sitePC c.base 18 := by
    change c.base + 92#64 + (-20#64) = c.base + 72#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-20#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 72 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump33 (e : Boundary c p s) (l : Live c p s t 33) :
    (executeScalar (siteAt 33).scalar).run (prepared c.base 33 t) = .ok (.Retire_Success ())
      (put (prepared c.base 33 t) .nextPC (sitePC c.base 27)) := by
  have cur : (prepared c.base 33 t).regs.get? .PC = some (sitePC c.base 33) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 33 + sign_extend (m := 64) (-24#21) = sitePC c.base 27 := by
    change c.base + 132#64 + (-24#64) = c.base + 108#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-24#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 108 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (7 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 7 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (7 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (7 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


end Libp2p.PBBytes.RISCV64
