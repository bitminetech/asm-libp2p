import Proofs.HeapFreeRISCV64Scalar
import Proofs.GSAllocRISCV64Ready
import Proofs.GSAllocRISCV64Safe
noncomputable section
namespace Libp2p.GSAlloc.RISCV64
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


theorem branch6 (e : Boundary c p s) (l : Live c p s t 6) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 6 t
    (executeScalar (siteAt 6).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 57) else m) := by
  let m := prepared c.base 6 t
  have cur : m.regs.get? .PC = some (sitePC c.base 6) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 6 + sign_extend (m := 64) (204#13) = sitePC c.base 57 := by
    change c.base + 24#64 + (204#64) = c.base + 228#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 57) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 228 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 14) 204 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch8 (e : Boundary c p s) (l : Live c p s t 8) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x11 = some y) :
    let m := prepared c.base 8 t
    (executeScalar (siteAt 8).scalar).run m = .ok (.Retire_Success ())
      (if y.toNat ≤ x.toNat then put m .nextPC (sitePC c.base 13) else m) := by
  let m := prepared c.base 8 t
  have cur : m.regs.get? .PC = some (sitePC c.base 8) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 8 + sign_extend (m := 64) (20#13) = sitePC c.base 13 := by
    change c.base + 32#64 + (20#64) = c.base + 52#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 13) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 52 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg11 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bgeu m _ _ _ _ _ (20#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch16 (e : Boundary c p s) (l : Live c p s t 16) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 16 t
    (executeScalar (siteAt 16).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 22) else m) := by
  let m := prepared c.base 16 t
  have cur : m.regs.get? .PC = some (sitePC c.base 16) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 16 + sign_extend (m := 64) (24#13) = sitePC c.base 22 := by
    change c.base + 64#64 + (24#64) = c.base + 88#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 22) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 88 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 7) false x y _ _ (24#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch17 (e : Boundary c p s) (l : Live c p s t 17) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 17 t
    (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 57) else m) := by
  let m := prepared c.base 17 t
  have cur : m.regs.get? .PC = some (sitePC c.base 17) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (160#13) = sitePC c.base 57 := by
    change c.base + 68#64 + (160#64) = c.base + 228#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 57) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 228 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 16) true x y _ _ (160#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch29 (e : Boundary c p s) (l : Live c p s t 29) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 29 t
    (executeScalar (siteAt 29).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 33) else m) := by
  let m := prepared c.base 29 t
  have cur : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 29 + sign_extend (m := 64) (16#13) = sitePC c.base 33 := by
    change c.base + 116#64 + (16#64) = c.base + 132#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 33) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 132 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 6) (.Regidx 7) true x y _ _ (16#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch37 (e : Boundary c p s) (l : Live c p s t 37) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x11 = some y) :
    let m := prepared c.base 37 t
    (executeScalar (siteAt 37).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 37 t
  have cur : m.regs.get? .PC = some (sitePC c.base 37) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 37 + sign_extend (m := 64) (56#13) = sitePC c.base 51 := by
    change c.base + 148#64 + (56#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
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


theorem jump12 (e : Boundary c p s) (l : Live c p s t 12) :
    (executeScalar (siteAt 12).scalar).run (prepared c.base 12 t) = .ok (.Retire_Success ())
      (put (prepared c.base 12 t) .nextPC (sitePC c.base 6)) := by
  have cur : (prepared c.base 12 t).regs.get? .PC = some (sitePC c.base 12) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 12 + sign_extend (m := 64) (-24#21) = sitePC c.base 6 := by
    change c.base + 48#64 + (-24#64) = c.base + 24#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-24#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 24 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump21 (e : Boundary c p s) (l : Live c p s t 21) :
    (executeScalar (siteAt 21).scalar).run (prepared c.base 21 t) = .ok (.Retire_Success ())
      (put (prepared c.base 21 t) .nextPC (sitePC c.base 15)) := by
  have cur : (prepared c.base 21 t).regs.get? .PC = some (sitePC c.base 21) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (-24#21) = sitePC c.base 15 := by
    change c.base + 84#64 + (-24#64) = c.base + 60#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-24#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 60 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump50 (e : Boundary c p s) (l : Live c p s t 50) :
    (executeScalar (siteAt 50).scalar).run (prepared c.base 50 t) = .ok (.Retire_Success ())
      (put (prepared c.base 50 t) .nextPC (sitePC c.base 37)) := by
  have cur : (prepared c.base 50 t).regs.get? .PC = some (sitePC c.base 50) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 50 + sign_extend (m := 64) (-52#21) = sitePC c.base 37 := by
    change c.base + 200#64 + (-52#64) = c.base + 148#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (-52#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 148 (by decide))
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


end Libp2p.GSAlloc.RISCV64
