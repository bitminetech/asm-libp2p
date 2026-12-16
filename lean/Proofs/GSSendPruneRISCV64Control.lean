import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.GSSendPruneRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.GSSendPrune.RISCV64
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

variable {i j : Fin 90}

def redirect (b : Address) (i j : Fin 90) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 90) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 90) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 90) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

def go (b : Address) (i j : Fin 90) (t : Machine) (test : Prop) [Decidable test] :=
  if test then redirect b i j t else proceed b i t

theorem go_other (b : Address) (i j : Fin 90) (t : Machine) (test : Prop) [Decidable test]
    (r : Register) (pc : r ≠ .PC) (next : r ≠ .nextPC) :
    (go b i j t test).regs.get? r = t.regs.get? r := by
  unfold go
  split
  · exact redirected _ _ _ _ _ pc next
  · exact proceeded _ _ _ _ pc next

theorem go_mem (b : Address) (i j : Fin 90) (t : Machine) (test : Prop) [Decidable test] :
    (go b i j t test).mem = t.mem := by unfold go; split <;> rfl

theorem Live.choose {k : Fin 90} (l : Live c p s t i) (e : Boundary c p s)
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



theorem branch10 (e : Boundary c p s) (l : Live c p s t 10) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 10 t
    (executeScalar (siteAt 10).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 8) else m) := by
  let m := prepared c.base 10 t
  have cur : m.regs.get? .PC = some (sitePC c.base 10) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 10 + sign_extend (m := 64) (-8#13) = sitePC c.base 8 := by
    change c.base + 40#64 + (-8#64) = c.base + 32#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 8) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 32 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 0) false x 0#64 _ _ (-8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 13) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (-8#13) = sitePC c.base 13 := by
    change c.base + 60#64 + (-8#64) = c.base + 52#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 13) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 52 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 0) false x 0#64 _ _ (-8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 19) else m) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (-8#13) = sitePC c.base 19 := by
    change c.base + 84#64 + (-8#64) = c.base + 76#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 19) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 76 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 0) false x 0#64 _ _ (-8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch28 (e : Boundary c p s) (l : Live c p s t 28) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 28 t
    (executeScalar (siteAt 28).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 86) else m) := by
  let m := prepared c.base 28 t
  have cur : m.regs.get? .PC = some (sitePC c.base 28) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 28 + sign_extend (m := 64) (232#13) = sitePC c.base 86 := by
    change c.base + 112#64 + (232#64) = c.base + 344#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 86) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 344 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 0) true x 0#64 _ _ (232#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch36 (e : Boundary c p s) (l : Live c p s t 36) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 36 t
    (executeScalar (siteAt 36).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 42) else m) := by
  let m := prepared c.base 36 t
  have cur : m.regs.get? .PC = some (sitePC c.base 36) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 36 + sign_extend (m := 64) (24#13) = sitePC c.base 42 := by
    change c.base + 144#64 + (24#64) = c.base + 168#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 42) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 168 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 14) (.Regidx 16) (24#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch41 (e : Boundary c p s) (l : Live c p s t 41) :
    let m := prepared c.base 41 t
    (executeScalar (siteAt 41).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 36)) := by
  let m := prepared c.base 41 t
  have cur : m.regs.get? .PC = some (sitePC c.base 41) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 41 + sign_extend (m := 64) (-20#21) = sitePC c.base 36 := by
    change c.base + 164#64 + (-20#64) = c.base + 144#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 36) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 144 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-20#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

theorem branch50 (e : Boundary c p s) (l : Live c p s t 50) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 50 t
    (executeScalar (siteAt 50).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 56) else m) := by
  let m := prepared c.base 50 t
  have cur : m.regs.get? .PC = some (sitePC c.base 50) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 50 + sign_extend (m := 64) (24#13) = sitePC c.base 56 := by
    change c.base + 200#64 + (24#64) = c.base + 224#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 56) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 224 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 14) (.Regidx 16) (24#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch55 (e : Boundary c p s) (l : Live c p s t 55) :
    let m := prepared c.base 55 t
    (executeScalar (siteAt 55).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 50)) := by
  let m := prepared c.base 55 t
  have cur : m.regs.get? .PC = some (sitePC c.base 55) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 55 + sign_extend (m := 64) (-20#21) = sitePC c.base 50 := by
    change c.base + 220#64 + (-20#64) = c.base + 200#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 50) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 200 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-20#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

theorem branch62 (e : Boundary c p s) (l : Live c p s t 62) {x : Address}
    (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 62 t
    (executeScalar (siteAt 62).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 69) else m) := by
  let m := prepared c.base 62 t
  have cur : m.regs.get? .PC = some (sitePC c.base 62) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 62 + sign_extend (m := 64) (28#13) = sitePC c.base 69 := by
    change c.base + 248#64 + (28#64) = c.base + 276#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 69) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 276 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 0) true x 0#64 _ _ (28#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch68 (e : Boundary c p s) (l : Live c p s t 68) :
    let m := prepared c.base 68 t
    (executeScalar (siteAt 68).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 62)) := by
  let m := prepared c.base 68 t
  have cur : m.regs.get? .PC = some (sitePC c.base 68) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 68 + sign_extend (m := 64) (-24#21) = sitePC c.base 62 := by
    change c.base + 272#64 + (-24#64) = c.base + 248#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 62) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 248 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-24#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex


theorem branch74 (e : Boundary c p s) (l : Live c p s t 74) {x y : Address}
    (left : t.regs.get? .x14 = some x) (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 74 t
    (executeScalar (siteAt 74).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 80) else m) := by
  let m := prepared c.base 74 t
  have cur : m.regs.get? .PC = some (sitePC c.base 74) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 74 + sign_extend (m := 64) (24#13) = sitePC c.base 80 := by
    change c.base + 296#64 + (24#64) = c.base + 320#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 80) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 320 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  exact KeepOutbound.RISCV64.execute_bltu m _ x y (.Regidx 14) (.Regidx 16) (24#13) _
    cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch79 (e : Boundary c p s) (l : Live c p s t 79) :
    let m := prepared c.base 79 t
    (executeScalar (siteAt 79).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 74)) := by
  let m := prepared c.base 79 t
  have cur : m.regs.get? .PC = some (sitePC c.base 79) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 79 + sign_extend (m := 64) (-20#21) = sitePC c.base 74 := by
    change c.base + 316#64 + (-20#64) = c.base + 296#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 74) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 296 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ _ (-20#21) cur
    (read_put _ _ _) (by rw [dest]; exact aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex


end Libp2p.GSSendPrune.RISCV64
