import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.GSSendIdsRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.GSSendIds.RISCV64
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

variable {i j : Fin 58}

def redirect (b : Address) (i j : Fin 58) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 58) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 58) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 58) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

def go (b : Address) (i j : Fin 58) (t : Machine) (test : Prop) [Decidable test] :=
  if test then redirect b i j t else proceed b i t

theorem go_other (b : Address) (i j : Fin 58) (t : Machine) (test : Prop) [Decidable test]
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (go b i j t test).regs.get? r = t.regs.get? r := by
  unfold go
  split
  · exact redirected _ _ _ _ _ pc next
  · exact proceeded _ _ _ _ pc next

theorem go_mem (b : Address) (i j : Fin 58) (t : Machine) (test : Prop) [Decidable test] :
    (go b i j t test).mem = t.mem := by unfold go; split <;> rfl

theorem Live.choose {k : Fin 58} (l : Live c p s t i) (e : Boundary c p s)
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



theorem branch11 (e : Boundary c p s) (l : Live c p s t 11) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 11 t
    (executeScalar (siteAt 11).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 9) else m) := by
  let m := prepared c.base 11 t
  have cur : m.regs.get? .PC = some (sitePC c.base 11) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 11 + sign_extend (m := 64) (-8#13) = sitePC c.base 9 := by
    change c.base + 44#64 + (-8#64) = c.base + 36#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 9) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 36 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 0) false x 0#64 _ _ (-8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch18 (e : Boundary c p s) (l : Live c p s t 18) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 18 t
    (executeScalar (siteAt 18).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 54) else m) := by
  let m := prepared c.base 18 t
  have cur : m.regs.get? .PC = some (sitePC c.base 18) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 18 + sign_extend (m := 64) (144#13) = sitePC c.base 54 := by
    change c.base + 72#64 + (144#64) = c.base + 216#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 54) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 0) true x 0#64 _ _ (144#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch23 (e : Boundary c p s) (l : Live c p s t 23) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 23 t
    (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 23 t
  have cur : m.regs.get? .PC = some (sitePC c.base 23) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (104#13) = sitePC c.base 49 := by
    change c.base + 92#64 + (104#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) true x 0#64 _ _ (104#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch28 (e : Boundary c p s) (l : Live c p s t 28) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 28 t
    (executeScalar (siteAt 28).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 34) else m) := by
  let m := prepared c.base 28 t
  have cur : m.regs.get? .PC = some (sitePC c.base 28) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 28 + sign_extend (m := 64) (24#13) = sitePC c.base 34 := by
    change c.base + 112#64 + (24#64) = c.base + 136#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 34) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 136 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 14) (.Regidx 16) (24#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch33 (e : Boundary c p s) (l : Live c p s t 33) :
    let m := prepared c.base 33 t
    (executeScalar (siteAt 33).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 28)) := by
  let m := prepared c.base 33 t
  have cur : m.regs.get? .PC = some (sitePC c.base 33) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 33 + sign_extend (m := 64) (-20#21) = sitePC c.base 28 := by
    change c.base + 132#64 + (-20#64) = c.base + 112#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 28) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 112 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-20#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

theorem branch37 (e : Boundary c p s) (l : Live c p s t 37) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 37 t
    (executeScalar (siteAt 37).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 37 t
  have cur : m.regs.get? .PC = some (sitePC c.base 37) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 37 + sign_extend (m := 64) (40#13) = sitePC c.base 47 := by
    change c.base + 148#64 + (40#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) true x 0#64 _ _ (40#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch40 (e : Boundary c p s) (l : Live c p s t 40) {x : Address}
    (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 40 t
    (executeScalar (siteAt 40).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 40 t
  have cur : m.regs.get? .PC = some (sitePC c.base 40) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 40 + sign_extend (m := 64) (28#13) = sitePC c.base 47 := by
    change c.base + 160#64 + (28#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 0) true x 0#64 _ _ (28#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch46 (e : Boundary c p s) (l : Live c p s t 46) :
    let m := prepared c.base 46 t
    (executeScalar (siteAt 46).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 40)) := by
  let m := prepared c.base 46 t
  have cur : m.regs.get? .PC = some (sitePC c.base 46) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 46 + sign_extend (m := 64) (-24#21) = sitePC c.base 40 := by
    change c.base + 184#64 + (-24#64) = c.base + 160#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 40) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 160 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-24#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

theorem branch48 (e : Boundary c p s) (l : Live c p s t 48) :
    let m := prepared c.base 48 t
    (executeScalar (siteAt 48).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 22)) := by
  let m := prepared c.base 48 t
  have cur : m.regs.get? .PC = some (sitePC c.base 48) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 48 + sign_extend (m := 64) (-104#21) = sitePC c.base 22 := by
    change c.base + 192#64 + (-104#64) = c.base + 88#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 22) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 88 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-104#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

end Libp2p.GSSendIds.RISCV64
