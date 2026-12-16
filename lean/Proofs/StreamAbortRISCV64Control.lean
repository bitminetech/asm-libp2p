import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.StreamAbortRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.StreamAbort.RISCV64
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

variable {i j : Fin 41}

def redirect (b : Address) (i j : Fin 41) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 41) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 41) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 41) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

def go (b : Address) (i j : Fin 41) (t : Machine) (test : Prop) [Decidable test] :=
  if test then redirect b i j t else proceed b i t

theorem go_other (b : Address) (i j : Fin 41) (t : Machine) (test : Prop) [Decidable test]
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (go b i j t test).regs.get? r = t.regs.get? r := by
  unfold go
  split
  · exact redirected _ _ _ _ _ pc next
  · exact proceeded _ _ _ _ pc next

theorem go_mem (b : Address) (i j : Fin 41) (t : Machine) (test : Prop) [Decidable test] :
    (go b i j t test).mem = t.mem := by unfold go; split <;> rfl

theorem Live.choose {k : Fin 41} (l : Live c p s t i) (e : Boundary c p s)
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



theorem branch13 (e : Boundary c p s) (l : Live c p s t 13) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 13 t
    (executeScalar (siteAt 13).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 21) else m) := by
  let m := prepared c.base 13 t
  have cur : m.regs.get? .PC = some (sitePC c.base 13) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 13 + sign_extend (m := 64) (32#13) = sitePC c.base 21 := by
    change c.base + 52#64 + (32#64) = c.base + 84#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 21) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 84 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 6) false x y _ _ (32#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address}
    (left : t.regs.get? .x7 = some x) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 37) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (88#13) = sitePC c.base 37 := by
    change c.base + 60#64 + (88#64) = c.base + 148#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 37) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 148 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 7) (.Regidx 0) true x 0#64 _ _ (88#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch17 (e : Boundary c p s) (l : Live c p s t 17) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 17 t
    (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 37) else m) := by
  let m := prepared c.base 17 t
  have cur : m.regs.get? .PC = some (sitePC c.base 17) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (80#13) = sitePC c.base 37 := by
    change c.base + 68#64 + (80#64) = c.base + 148#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 37) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 148 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 6) 80 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) {x : Address}
    (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 37) else m) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (64#13) = sitePC c.base 37 := by
    change c.base + 84#64 + (64#64) = c.base + 148#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 37) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 148 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 0) false x 0#64 _ _ (64#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch23 (e : Boundary c p s) (l : Live c p s t 23) {x : Address}
    (left : t.regs.get? .x7 = some x) :
    let m := prepared c.base 23 t
    (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 37) else m) := by
  let m := prepared c.base 23 t
  have cur : m.regs.get? .PC = some (sitePC c.base 23) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (56#13) = sitePC c.base 37 := by
    change c.base + 92#64 + (56#64) = c.base + 148#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 37) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 148 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 7) (.Regidx 0) true x 0#64 _ _ (56#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch25 (e : Boundary c p s) (l : Live c p s t 25) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 25 t
    (executeScalar (siteAt 25).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 37) else m) := by
  let m := prepared c.base 25 t
  have cur : m.regs.get? .PC = some (sitePC c.base 25) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (48#13) = sitePC c.base 37 := by
    change c.base + 100#64 + (48#64) = c.base + 148#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 37) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 148 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 6) false x y _ _ (48#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch27 (e : Boundary c p s) (l : Live c p s t 27) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 27 t
    (executeScalar (siteAt 27).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 37) else m) := by
  let m := prepared c.base 27 t
  have cur : m.regs.get? .PC = some (sitePC c.base 27) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 27 + sign_extend (m := 64) (40#13) = sitePC c.base 37 := by
    change c.base + 108#64 + (40#64) = c.base + 148#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 37) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 148 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 6) 40 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch20 (e : Boundary c p s) (l : Live c p s t 20) :
    let m := prepared c.base 20 t
    (executeScalar (siteAt 20).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 32)) := by
  let m := prepared c.base 20 t
  have cur : m.regs.get? .PC = some (sitePC c.base 20) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 20 + sign_extend (m := 64) (48#21) = sitePC c.base 32 := by
    change c.base + 80#64 + (48#64) = c.base + 128#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 32) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 128 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (48#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex


end Libp2p.StreamAbort.RISCV64
