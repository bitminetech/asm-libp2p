import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.FanoutListRISCV64BoardRecorded
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.Candidates.RISCV64.OnBoard
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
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

variable {i j : Fin 80}

def redirect (b : Address) (i j : Fin 80) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 80) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 80) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 80) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch3 (e : Boundary c p s) (l : Live c p s t 3) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 3 t
    (executeScalar (siteAt 3).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 77) else m) := by
  let m := prepared c.base 3 t
  have cur : m.regs.get? .PC = some (sitePC c.base 3) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 3 + sign_extend (m := 64) (296#13) = sitePC c.base 77 := by
    change c.base + 12#64 + (296#64) = c.base + 308#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 77) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 308 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 14) (.Regidx 16) 296 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch6 (e : Boundary c p s) (l : Live c p s t 6) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 6 t
    (executeScalar (siteAt 6).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 6 t
  have cur : m.regs.get? .PC = some (sitePC c.base 6) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 6 + sign_extend (m := 64) (264#13) = sitePC c.base 72 := by
    change c.base + 24#64 + (264#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 6) false x y _ _ (264#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch9 (e : Boundary c p s) (l : Live c p s t 9) {x : Address}
    (left : t.regs.get? .x17 = some x)  :
    let m := prepared c.base 9 t
    (executeScalar (siteAt 9).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 9 t
  have cur : m.regs.get? .PC = some (sitePC c.base 9) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 9 + sign_extend (m := 64) (252#13) = sitePC c.base 72 := by
    change c.base + 36#64 + (252#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 0) true x 0#64 _ _ (252#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch12 (e : Boundary c p s) (l : Live c p s t 12) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 12 t
    (executeScalar (siteAt 12).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 12 t
  have cur : m.regs.get? .PC = some (sitePC c.base 12) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 12 + sign_extend (m := 64) (240#13) = sitePC c.base 72 := by
    change c.base + 48#64 + (240#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 6) true x y _ _ (240#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address}
    (left : t.regs.get? .x17 = some x)  :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 18) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (12#13) = sitePC c.base 18 := by
    change c.base + 60#64 + (12#64) = c.base + 72#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 18) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 72 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 0) true x 0#64 _ _ (12#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch17 (e : Boundary c p s) (l : Live c p s t 17) {x : Address}
    (left : t.regs.get? .x16 = some x)  :
    let m := prepared c.base 17 t
    (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 17 t
  have cur : m.regs.get? .PC = some (sitePC c.base 17) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (220#13) = sitePC c.base 72 := by
    change c.base + 68#64 + (220#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (220#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch23 (e : Boundary c p s) (l : Live c p s t 23) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 23 t
    (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 23 t
  have cur : m.regs.get? .PC = some (sitePC c.base 23) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (196#13) = sitePC c.base 72 := by
    change c.base + 92#64 + (196#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 6) (.Regidx 17) false x y _ _ (196#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch27 (e : Boundary c p s) (l : Live c p s t 27) {x : Address}
    (left : t.regs.get? .x6 = some x)  :
    let m := prepared c.base 27 t
    (executeScalar (siteAt 27).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 27 t
  have cur : m.regs.get? .PC = some (sitePC c.base 27) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 27 + sign_extend (m := 64) (180#13) = sitePC c.base 72 := by
    change c.base + 108#64 + (180#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 6) (.Regidx 0) false x 0#64 _ _ (180#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch29 (e : Boundary c p s) (l : Live c p s t 29) {x : Address}
    (left : t.regs.get? .x17 = some x)  :
    let m := prepared c.base 29 t
    (executeScalar (siteAt 29).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 33) else m) := by
  let m := prepared c.base 29 t
  have cur : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 29 + sign_extend (m := 64) (16#13) = sitePC c.base 33 := by
    change c.base + 116#64 + (16#64) = c.base + 132#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 33) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 132 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 17) (.Regidx 0) true x 0#64 _ _ (16#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch32 (e : Boundary c p s) (l : Live c p s t 32) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 32 t
    (executeScalar (siteAt 32).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 32 t
  have cur : m.regs.get? .PC = some (sitePC c.base 32) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 32 + sign_extend (m := 64) (160#13) = sitePC c.base 72 := by
    change c.base + 128#64 + (160#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 17) (.Regidx 16) 160 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch36 (e : Boundary c p s) (l : Live c p s t 36) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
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
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 6) 24 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch39 (e : Boundary c p s) (l : Live c p s t 39) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 39 t
    (executeScalar (siteAt 39).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 39 t
  have cur : m.regs.get? .PC = some (sitePC c.base 39) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 39 + sign_extend (m := 64) (40#13) = sitePC c.base 49 := by
    change c.base + 156#64 + (40#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 6) (.Regidx 16) 40 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch44 (e : Boundary c p s) (l : Live c p s t 44) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 44 t
    (executeScalar (siteAt 44).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 44 t
  have cur : m.regs.get? .PC = some (sitePC c.base 44) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 44 + sign_extend (m := 64) (20#13) = sitePC c.base 49 := by
    change c.base + 176#64 + (20#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 6) (.Regidx 16) 20 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch53 (e : Boundary c p s) (l : Live c p s t 53) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 53 t
    (executeScalar (siteAt 53).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 59) else m) := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (24#13) = sitePC c.base 59 := by
    change c.base + 212#64 + (24#64) = c.base + 236#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 59) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 236 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 17) (.Regidx 6) 24 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch56 (e : Boundary c p s) (l : Live c p s t 56) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 56 t
    (executeScalar (siteAt 56).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 66) else m) := by
  let m := prepared c.base 56 t
  have cur : m.regs.get? .PC = some (sitePC c.base 56) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 56 + sign_extend (m := 64) (40#13) = sitePC c.base 66 := by
    change c.base + 224#64 + (40#64) = c.base + 264#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 66) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 264 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 6) (.Regidx 17) 40 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch61 (e : Boundary c p s) (l : Live c p s t 61) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 61 t
    (executeScalar (siteAt 61).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 66) else m) := by
  let m := prepared c.base 61 t
  have cur : m.regs.get? .PC = some (sitePC c.base 61) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 61 + sign_extend (m := 64) (20#13) = sitePC c.base 66 := by
    change c.base + 244#64 + (20#64) = c.base + 264#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 66) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 264 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 6) (.Regidx 17) 20 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch67 (e : Boundary c p s) (l : Live c p s t 67) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 67 t
    (executeScalar (siteAt 67).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 67 t
  have cur : m.regs.get? .PC = some (sitePC c.base 67) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 67 + sign_extend (m := 64) (20#13) = sitePC c.base 72 := by
    change c.base + 268#64 + (20#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 17) 20 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump41 (e : Boundary c p s) (l : Live c p s t 41) :
    (executeScalar (siteAt 41).scalar).run (prepared c.base 41 t) = .ok (.Retire_Success ())
      (put (prepared c.base 41 t) .nextPC (sitePC c.base 50)) := by
  have cur : (prepared c.base 41 t).regs.get? .PC = some (sitePC c.base 41) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 41 + sign_extend (m := 64) (36#21) = sitePC c.base 50 := by
    change c.base + 164#64 + (36#64) = c.base + 200#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (36#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 200 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump48 (e : Boundary c p s) (l : Live c p s t 48) :
    (executeScalar (siteAt 48).scalar).run (prepared c.base 48 t) = .ok (.Retire_Success ())
      (put (prepared c.base 48 t) .nextPC (sitePC c.base 50)) := by
  have cur : (prepared c.base 48 t).regs.get? .PC = some (sitePC c.base 48) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 48 + sign_extend (m := 64) (8#21) = sitePC c.base 50 := by
    change c.base + 192#64 + (8#64) = c.base + 200#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (8#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 200 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump58 (e : Boundary c p s) (l : Live c p s t 58) :
    (executeScalar (siteAt 58).scalar).run (prepared c.base 58 t) = .ok (.Retire_Success ())
      (put (prepared c.base 58 t) .nextPC (sitePC c.base 67)) := by
  have cur : (prepared c.base 58 t).regs.get? .PC = some (sitePC c.base 58) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 58 + sign_extend (m := 64) (36#21) = sitePC c.base 67 := by
    change c.base + 232#64 + (36#64) = c.base + 268#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (36#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump65 (e : Boundary c p s) (l : Live c p s t 65) :
    (executeScalar (siteAt 65).scalar).run (prepared c.base 65 t) = .ok (.Retire_Success ())
      (put (prepared c.base 65 t) .nextPC (sitePC c.base 67)) := by
  have cur : (prepared c.base 65 t).regs.get? .PC = some (sitePC c.base 65) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 65 + sign_extend (m := 64) (8#21) = sitePC c.base 67 := by
    change c.base + 260#64 + (8#64) = c.base + 268#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (8#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump76 (e : Boundary c p s) (l : Live c p s t 76) :
    (executeScalar (siteAt 76).scalar).run (prepared c.base 76 t) = .ok (.Retire_Success ())
      (put (prepared c.base 76 t) .nextPC (sitePC c.base 2)) := by
  have cur : (prepared c.base 76 t).regs.get? .PC = some (sitePC c.base 76) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 76 + sign_extend (m := 64) (2096856#21) = sitePC c.base 2 := by
    change c.base + 304#64 + (18446744073709551320#64) = c.base + 8#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2096856#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 8 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

end Libp2p.Candidates.RISCV64.OnBoard
