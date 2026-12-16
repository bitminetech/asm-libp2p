import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.ChunkTakeRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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

variable {i j : Fin 42}

def redirect (b : Address) (i j : Fin 42) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 42) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 42) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 42) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

def go (b : Address) (i j : Fin 42) (t : Machine) (test : Prop) [Decidable test] :=
  if test then redirect b i j t else proceed b i t

theorem go_other (b : Address) (i j : Fin 42) (t : Machine) (test : Prop) [Decidable test]
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (go b i j t test).regs.get? r = t.regs.get? r := by
  unfold go
  split
  · exact redirected _ _ _ _ _ pc next
  · exact proceeded _ _ _ _ pc next

theorem go_mem (b : Address) (i j : Fin 42) (t : Machine) (test : Prop) [Decidable test] :
    (go b i j t test).mem = t.mem := by unfold go; split <;> rfl

theorem Live.choose {k : Fin 42} (l : Live c p s t i) (e : Boundary c p s)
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


theorem branch8 (e : Boundary c p s) (l : Live c p s t 8) {x y : Address}
    (left : t.regs.get? .x17 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 8 t
    (executeScalar (siteAt 8).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 10) else m) := by
  let m := prepared c.base 8 t
  have cur : m.regs.get? .PC = some (sitePC c.base 8) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 8 + sign_extend (m := 64) (8#13) = sitePC c.base 10 := by
    change c.base + 32#64 + (8#64) = c.base + 40#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 10) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 40 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 17) (.Regidx 5) (8#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address}
    (left : t.regs.get? .x5 = some x) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 22) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (28#13) = sitePC c.base 22 := by
    change c.base + 60#64 + (28#64) = c.base + 88#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 22) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 88 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 0) true x 0#64 _ _ (28#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 15)) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (-24#21) = sitePC c.base 15 := by
    change c.base + 84#64 + (-24#64) = c.base + 60#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 15) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 60 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-24#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

theorem branch30 (e : Boundary c p s) (l : Live c p s t 30) {x y : Address}
    (left : t.regs.get? .x16 = some x) (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 30 t
    (executeScalar (siteAt 30).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 33) else m) := by
  let m := prepared c.base 30 t
  have cur : m.regs.get? .PC = some (sitePC c.base 30) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 30 + sign_extend (m := 64) (12#13) = sitePC c.base 33 := by
    change c.base + 120#64 + (12#64) = c.base + 132#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 33) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 132 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 15) true x y _ _ (12#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch32 (e : Boundary c p s) (l : Live c p s t 32) :
    let m := prepared c.base 32 t
    (executeScalar (siteAt 32).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 39)) := by
  let m := prepared c.base 32 t
  have cur : m.regs.get? .PC = some (sitePC c.base 32) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 32 + sign_extend (m := 64) (28#21) = sitePC c.base 39 := by
    change c.base + 128#64 + (28#64) = c.base + 156#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 39) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 156 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (28#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

theorem branch36 (e : Boundary c p s) (l : Live c p s t 36) {x y : Address}
    (left : t.regs.get? .x13 = some x) (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 36 t
    (executeScalar (siteAt 36).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 38) else m) := by
  let m := prepared c.base 36 t
  have cur : m.regs.get? .PC = some (sitePC c.base 36) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 36 + sign_extend (m := 64) (8#13) = sitePC c.base 38 := by
    change c.base + 144#64 + (8#64) = c.base + 152#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 38) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 13) (.Regidx 5) false x y _ _ (8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

end Libp2p.ChunkTake.RISCV64
