import Proofs.HeapFreeRISCV64Scalar
import Proofs.HeapAllocRISCV64Ready
import Proofs.HeapAllocRISCV64Safe
noncomputable section
namespace Libp2p.HeapAlloc.RISCV64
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


theorem branch5 (e : Boundary c p s) (l : Live c p s t 5) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 5 t
    (executeScalar (siteAt 5).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 52) else m) := by
  let m := prepared c.base 5 t
  have cur : m.regs.get? .PC = some (sitePC c.base 5) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 5 + sign_extend (m := 64) (188#13) = sitePC c.base 52 := by
    change c.base + 20#64 + (188#64) = c.base + 208#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 52) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 208 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 14) 188 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch7 (e : Boundary c p s) (l : Live c p s t 7) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x11 = some y) :
    let m := prepared c.base 7 t
    (executeScalar (siteAt 7).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 12) else m) := by
  let m := prepared c.base 7 t
  have cur : m.regs.get? .PC = some (sitePC c.base 7) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 7 + sign_extend (m := 64) (20#13) = sitePC c.base 12 := by
    change c.base + 28#64 + (20#64) = c.base + 48#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 12) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 48 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg11 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ _ _ (20#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 21) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (24#13) = sitePC c.base 21 := by
    change c.base + 60#64 + (24#64) = c.base + 84#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 21) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 84 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 7) false x y _ _ (24#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch16 (e : Boundary c p s) (l : Live c p s t 16) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 16 t
    (executeScalar (siteAt 16).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 52) else m) := by
  let m := prepared c.base 16 t
  have cur : m.regs.get? .PC = some (sitePC c.base 16) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 16 + sign_extend (m := 64) (144#13) = sitePC c.base 52 := by
    change c.base + 64#64 + (144#64) = c.base + 208#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 52) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 208 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 16) true x y _ _ (144#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch28 (e : Boundary c p s) (l : Live c p s t 28) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 28 t
    (executeScalar (siteAt 28).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 32) else m) := by
  let m := prepared c.base 28 t
  have cur : m.regs.get? .PC = some (sitePC c.base 28) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 28 + sign_extend (m := 64) (16#13) = sitePC c.base 32 := by
    change c.base + 112#64 + (16#64) = c.base + 128#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 32) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 128 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 6) (.Regidx 7) true x y _ _ (16#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch32 (e : Boundary c p s) (l : Live c p s t 32) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x11 = some y) :
    let m := prepared c.base 32 t
    (executeScalar (siteAt 32).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 46) else m) := by
  let m := prepared c.base 32 t
  have cur : m.regs.get? .PC = some (sitePC c.base 32) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 32 + sign_extend (m := 64) (56#13) = sitePC c.base 46 := by
    change c.base + 128#64 + (56#64) = c.base + 184#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 46) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 184 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg11 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 11) true x y _ _ (56#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump11 (e : Boundary c p s) (l : Live c p s t 11) :
    (executeScalar (siteAt 11).scalar).run (prepared c.base 11 t) = .ok (.Retire_Success ())
      (put (prepared c.base 11 t) .nextPC (sitePC c.base 5)) := by
  have cur : (prepared c.base 11 t).regs.get? .PC = some (sitePC c.base 11) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 11 + sign_extend (m := 64) (-24#21) = sitePC c.base 5 := by
    change c.base + 44#64 + (-24#64) = c.base + 20#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-24#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 20 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump20 (e : Boundary c p s) (l : Live c p s t 20) :
    (executeScalar (siteAt 20).scalar).run (prepared c.base 20 t) = .ok (.Retire_Success ())
      (put (prepared c.base 20 t) .nextPC (sitePC c.base 14)) := by
  have cur : (prepared c.base 20 t).regs.get? .PC = some (sitePC c.base 20) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 20 + sign_extend (m := 64) (-24#21) = sitePC c.base 14 := by
    change c.base + 80#64 + (-24#64) = c.base + 56#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-24#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 56 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump45 (e : Boundary c p s) (l : Live c p s t 45) :
    (executeScalar (siteAt 45).scalar).run (prepared c.base 45 t) = .ok (.Retire_Success ())
      (put (prepared c.base 45 t) .nextPC (sitePC c.base 32)) := by
  have cur : (prepared c.base 45 t).regs.get? .PC = some (sitePC c.base 45) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 45 + sign_extend (m := 64) (-52#21) = sitePC c.base 32 := by
    change c.base + 180#64 + (-52#64) = c.base + 128#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-52#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 128 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (1 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 1 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (1 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (1 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


theorem execute_slli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value <<< (32 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 32 src dst .SLLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_left value
      (Sail.BitVec.extractLsb (32 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value <<< (32 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl


end Libp2p.HeapAlloc.RISCV64
