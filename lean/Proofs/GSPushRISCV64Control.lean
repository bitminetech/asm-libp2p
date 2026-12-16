import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.GSPushRISCV64Nested
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.GSPush.RISCV64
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

variable {i j : Fin 43}

def redirect (b : Address) (i j : Fin 43) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 43) (t : Machine) :=
  put (prepared b i t) .PC (sequentialTarget b i)

theorem Live.taken (l : Live c p s t i) (e : Boundary c p s)
    (ex : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (put (prepared c.base i t) .nextPC (sitePC c.base j))) :
    Edge c i t (redirect c.base i j t) ∧ Live c p s (redirect c.base i j t) j :=
  ⟨l.step e ex (read_put _ _ _),((l.stable.put .nextPC _ rfl).put .nextPC _ rfl).put .PC _ rfl,
    l.loaded,read_put _ _ _⟩

theorem Live.fall (l : Live c p s t i) (e : Boundary c p s)
    (seq : sequentialTarget 0 i = sitePC 0 j)
    (ex : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (prepared c.base i t)) :
    Edge c i t (proceed c.base i t) ∧ Live c p s (proceed c.base i t) j :=
  ⟨l.step e ex (read_put _ _ _),(l.stable.put .nextPC _ rfl).put .PC _ rfl,l.loaded,
    (read_put _ _ _).trans (congrArg some (pc_next _ _ _ seq))⟩

theorem redirected (b : Address) (i j : Fin 43) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 43) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem execute_srli (s after : Machine) (src dst : regidx) (value : BitVec 64)
    (read : (rX_bits src).run s = .ok value s)
    (write : (wX_bits dst ((value >>> (32 : Nat)))).run s = .ok () after) :
    (execute_SHIFTIOP 32 src dst .SRLI).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_SHIFTIOP, run_bind, read, run_pure]
  have bits : Sail.shift_bits_right value
      (Sail.BitVec.extractLsb (32 : BitVec 6) (Int.ofNat Functions.log2_xlen - 1).toNat 0) = (value >>> (32 : Nat)) := by rfl
  erw [bits]
  erw [write]
  rfl



def go (b : Address) (i j : Fin 43) (t : Machine) (test : Prop) [Decidable test] :=
  if test then redirect b i j t else proceed b i t

theorem go_other (b : Address) (i j : Fin 43) (t : Machine) (test : Prop) [Decidable test]
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (go b i j t test).regs.get? r = t.regs.get? r := by
  unfold go
  split
  · exact redirected _ _ _ _ _ pc next
  · exact proceeded _ _ _ _ pc next

theorem go_mem (b : Address) (i j : Fin 43) (t : Machine) (test : Prop) [Decidable test] :
    (go b i j t test).mem = t.mem := by unfold go; split <;> rfl

theorem Live.choose {k : Fin 43} (l : Live c p s t i) (e : Boundary c p s)
    (seq : sequentialTarget 0 i = sitePC 0 k) (test : Prop) [Decidable test]
    (ex : (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (if test then put (prepared c.base i t) .nextPC (sitePC c.base j)
        else prepared c.base i t)) :
    Edge c i t (go c.base i j t test) ∧ Live c p s (go c.base i j t test) (if test then j else k) := by
  unfold go
  by_cases ok : test
  · rw [if_pos ok] at ex
    rw [if_pos ok,if_pos ok]
    exact l.taken e ex
  rw [if_neg ok] at ex
  rw [if_neg ok,if_neg ok]
  exact l.fall e seq ex

theorem branch7 (e : Boundary c p s) (l : Live c p s t 7) {x y : Address}
    (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 7 t
    (executeScalar (siteAt 7).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 38) else m) := by
  let m := prepared c.base 7 t
  have cur : m.regs.get? .PC = some (sitePC c.base 7) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 7 + sign_extend (m := 64) (124#13) = sitePC c.base 38 := by
    change c.base + 28#64 + (124#64) = c.base + 152#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 38) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 6) (.Regidx 7) false x y _ _ (124#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch10 (e : Boundary c p s) (l : Live c p s t 10) {x : Address}
    (left : t.regs.get? .x6 = some x) :
    let m := prepared c.base 10 t
    (executeScalar (siteAt 10).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 38) else m) := by
  let m := prepared c.base 10 t
  have cur : m.regs.get? .PC = some (sitePC c.base 10) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 10 + sign_extend (m := 64) (112#13) = sitePC c.base 38 := by
    change c.base + 40#64 + (112#64) = c.base + 152#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 38) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 6) (.Regidx 0) true x 0#64 _ _ (112#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch13 (e : Boundary c p s) (l : Live c p s t 13) {x y : Address}
    (left : t.regs.get? .x6 = some x) (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 13 t
    (executeScalar (siteAt 13).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 38) else m) := by
  let m := prepared c.base 13 t
  have cur : m.regs.get? .PC = some (sitePC c.base 13) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 13 + sign_extend (m := 64) (100#13) = sitePC c.base 38 := by
    change c.base + 52#64 + (100#64) = c.base + 152#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 38) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 6) (.Regidx 7) true x y _ _ (100#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) {x y : Address}
    (left : t.regs.get? .x30 = some x) (right : t.regs.get? .x29 = some y) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 38) else m) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (68#13) = sitePC c.base 38 := by
    change c.base + 84#64 + (68#64) = c.base + 152#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 38) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg30 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg29 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 30) (.Regidx 29) (68#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch27 (e : Boundary c p s) (l : Live c p s t 27) {x y : Address}
    (left : t.regs.get? .x5 = some x) (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 27 t
    (executeScalar (siteAt 27).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 30) else m) := by
  let m := prepared c.base 27 t
  have cur : m.regs.get? .PC = some (sitePC c.base 27) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 27 + sign_extend (m := 64) (12#13) = sitePC c.base 30 := by
    change c.base + 108#64 + (12#64) = c.base + 120#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 30) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 120 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 7) true x y _ _ (12#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch29 (e : Boundary c p s) (l : Live c p s t 29) :
    let m := prepared c.base 29 t
    (executeScalar (siteAt 29).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 31)) := by
  let m := prepared c.base 29 t
  have cur : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 29 + sign_extend (m := 64) (8#21) = sitePC c.base 31 := by
    change c.base + 116#64 + (8#64) = c.base + 124#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 31) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 124 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (8#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

theorem branch37 (e : Boundary c p s) (l : Live c p s t 37) :
    let m := prepared c.base 37 t
    (executeScalar (siteAt 37).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 40)) := by
  let m := prepared c.base 37 t
  have cur : m.regs.get? .PC = some (sitePC c.base 37) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 37 + sign_extend (m := 64) (12#21) = sitePC c.base 40 := by
    change c.base + 148#64 + (12#64) = c.base + 160#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 40) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 160 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (12#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex
end Libp2p.GSPush.RISCV64
