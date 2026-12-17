import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlExtensionsRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlExtensions.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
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

variable {i j : Fin 95}

def redirect (b : Address) (i j : Fin 95) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 95) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 95) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 95) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch2 (e : Boundary c p s) (l : Live c p s t 2) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 2 t
    (executeScalar (siteAt 2).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 93) else m) := by
  let m := prepared c.base 2 t
  have cur : m.regs.get? .PC = some (sitePC c.base 2) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 2 + sign_extend (m := 64) (364#13) = sitePC c.base 93 := by
    change c.base + 8#64 + (364#64) = c.base + 372#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 93) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 372 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 0) false x 0#64 _ _ (364#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch9 (e : Boundary c p s) (l : Live c p s t 9) {x : Address}
    (left : t.regs.get? .x28 = some x) :
    let m := prepared c.base 9 t
    (executeScalar (siteAt 9).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 73) else m) := by
  let m := prepared c.base 9 t
  have cur : m.regs.get? .PC = some (sitePC c.base 9) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 9 + sign_extend (m := 64) (256#13) = sitePC c.base 73 := by
    change c.base + 36#64 + (256#64) = c.base + 292#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 73) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 292 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 0) true x 0#64 _ _ (256#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch12 (e : Boundary c p s) (l : Live c p s t 12) {x : Address}
    (left : t.regs.get? .x13 = some x) {y : Address} (right : t.regs.get? .x28 = some y) :
    let m := prepared c.base 12 t
    (executeScalar (siteAt 12).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 71) else m) := by
  let m := prepared c.base 12 t
  have cur : m.regs.get? .PC = some (sitePC c.base 12) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 12 + sign_extend (m := 64) (236#13) = sitePC c.base 71 := by
    change c.base + 48#64 + (236#64) = c.base + 284#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 71) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 284 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg28 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 13) (.Regidx 28) 236 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch17 (e : Boundary c p s) (l : Live c p s t 17) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 17 t
    (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 26) else m) := by
  let m := prepared c.base 17 t
  have cur : m.regs.get? .PC = some (sitePC c.base 17) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (36#13) = sitePC c.base 26 := by
    change c.base + 68#64 + (36#64) = c.base + 104#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 26) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 104 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 5) true x y _ _ (36#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch23 (e : Boundary c p s) (l : Live c p s t 23) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 23 t
    (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 27) else m) := by
  let m := prepared c.base 23 t
  have cur : m.regs.get? .PC = some (sitePC c.base 23) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (16#13) = sitePC c.base 27 := by
    change c.base + 92#64 + (16#64) = c.base + 108#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 27) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 108 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 5) 16 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch26 (e : Boundary c p s) (l : Live c p s t 26) {x : Address}
    (left : t.regs.get? .x16 = some x) :
    let m := prepared c.base 26 t
    (executeScalar (siteAt 26).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 71) else m) := by
  let m := prepared c.base 26 t
  have cur : m.regs.get? .PC = some (sitePC c.base 26) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 26 + sign_extend (m := 64) (180#13) = sitePC c.base 71 := by
    change c.base + 104#64 + (180#64) = c.base + 284#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 71) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 284 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) false x 0#64 _ _ (180#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch27 (e : Boundary c p s) (l : Live c p s t 27) {x : Address}
    (left : t.regs.get? .x29 = some x) :
    let m := prepared c.base 27 t
    (executeScalar (siteAt 27).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 59) else m) := by
  let m := prepared c.base 27 t
  have cur : m.regs.get? .PC = some (sitePC c.base 27) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 27 + sign_extend (m := 64) (128#13) = sitePC c.base 59 := by
    change c.base + 108#64 + (128#64) = c.base + 236#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 59) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 236 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg29 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 29) (.Regidx 0) false x 0#64 _ _ (128#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch29 (e : Boundary c p s) (l : Live c p s t 29) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 29 t
    (executeScalar (siteAt 29).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 71) else m) := by
  let m := prepared c.base 29 t
  have cur : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 29 + sign_extend (m := 64) (168#13) = sitePC c.base 71 := by
    change c.base + 116#64 + (168#64) = c.base + 284#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 71) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 284 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 15) (.Regidx 5) 168 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch33 (e : Boundary c p s) (l : Live c p s t 33) {x : Address}
    (left : t.regs.get? .x16 = some x) :
    let m := prepared c.base 33 t
    (executeScalar (siteAt 33).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 10) else m) := by
  let m := prepared c.base 33 t
  have cur : m.regs.get? .PC = some (sitePC c.base 33) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 33 + sign_extend (m := 64) (8100#13) = sitePC c.base 10 := by
    change c.base + 132#64 + (18446744073709551524#64) = c.base + 40#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 10) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 40 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (8100#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch35 (e : Boundary c p s) (l : Live c p s t 35) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 35 t
    (executeScalar (siteAt 35).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 10) else m) := by
  let m := prepared c.base 35 t
  have cur : m.regs.get? .PC = some (sitePC c.base 35) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 35 + sign_extend (m := 64) (8092#13) = sitePC c.base 10 := by
    change c.base + 140#64 + (18446744073709551516#64) = c.base + 40#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 10) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 40 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) true x y _ _ (8092#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch37 (e : Boundary c p s) (l : Live c p s t 37) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 37 t
    (executeScalar (siteAt 37).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 45) else m) := by
  let m := prepared c.base 37 t
  have cur : m.regs.get? .PC = some (sitePC c.base 37) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 37 + sign_extend (m := 64) (32#13) = sitePC c.base 45 := by
    change c.base + 148#64 + (32#64) = c.base + 180#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 45) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 180 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) true x y _ _ (32#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch39 (e : Boundary c p s) (l : Live c p s t 39) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 39 t
    (executeScalar (siteAt 39).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 71) else m) := by
  let m := prepared c.base 39 t
  have cur : m.regs.get? .PC = some (sitePC c.base 39) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 39 + sign_extend (m := 64) (128#13) = sitePC c.base 71 := by
    change c.base + 156#64 + (128#64) = c.base + 284#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 71) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 284 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) false x y _ _ (128#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch42 (e : Boundary c p s) (l : Live c p s t 42) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 42 t
    (executeScalar (siteAt 42).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 71) else m) := by
  let m := prepared c.base 42 t
  have cur : m.regs.get? .PC = some (sitePC c.base 42) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 42 + sign_extend (m := 64) (116#13) = sitePC c.base 71 := by
    change c.base + 168#64 + (116#64) = c.base + 284#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 71) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 284 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 5) 116 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch47 (e : Boundary c p s) (l : Live c p s t 47) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 47 t
    (executeScalar (siteAt 47).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 71) else m) := by
  let m := prepared c.base 47 t
  have cur : m.regs.get? .PC = some (sitePC c.base 47) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 47 + sign_extend (m := 64) (96#13) = sitePC c.base 71 := by
    change c.base + 188#64 + (96#64) = c.base + 284#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 71) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 284 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 5) 96 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch57 (e : Boundary c p s) (l : Live c p s t 57) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x28 = some y) :
    let m := prepared c.base 57 t
    (executeScalar (siteAt 57).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 57 t
  have cur : m.regs.get? .PC = some (sitePC c.base 57) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 57 + sign_extend (m := 64) (8168#13) = sitePC c.base 51 := by
    change c.base + 228#64 + (18446744073709551592#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg28 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 28) false x y _ _ (8168#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch61 (e : Boundary c p s) (l : Live c p s t 61) {x : Address}
    (left : t.regs.get? .x16 = some x) :
    let m := prepared c.base 61 t
    (executeScalar (siteAt 61).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 67) else m) := by
  let m := prepared c.base 61 t
  have cur : m.regs.get? .PC = some (sitePC c.base 61) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 61 + sign_extend (m := 64) (24#13) = sitePC c.base 67 := by
    change c.base + 244#64 + (24#64) = c.base + 268#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 67) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (24#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch63 (e : Boundary c p s) (l : Live c p s t 63) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 63 t
    (executeScalar (siteAt 63).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 71) else m) := by
  let m := prepared c.base 63 t
  have cur : m.regs.get? .PC = some (sitePC c.base 63) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 63 + sign_extend (m := 64) (32#13) = sitePC c.base 71 := by
    change c.base + 252#64 + (32#64) = c.base + 284#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 71) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 284 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 15) 32 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch79 (e : Boundary c p s) (l : Live c p s t 79) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 79 t
    (executeScalar (siteAt 79).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 86) else m) := by
  let m := prepared c.base 79 t
  have cur : m.regs.get? .PC = some (sitePC c.base 79) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 79 + sign_extend (m := 64) (28#13) = sitePC c.base 86 := by
    change c.base + 316#64 + (28#64) = c.base + 344#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 86) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 344 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 5) false x y _ _ (28#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch81 (e : Boundary c p s) (l : Live c p s t 81) {x : Address}
    (left : t.regs.get? .x29 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 81 t
    (executeScalar (siteAt 81).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 83) else m) := by
  let m := prepared c.base 81 t
  have cur : m.regs.get? .PC = some (sitePC c.base 81) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 81 + sign_extend (m := 64) (8#13) = sitePC c.base 83 := by
    change c.base + 324#64 + (8#64) = c.base + 332#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 83) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 332 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg29 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 29) (.Regidx 5) false x y _ _ (8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch87 (e : Boundary c p s) (l : Live c p s t 87) {x : Address}
    (left : t.regs.get? .x12 = some x) :
    let m := prepared c.base 87 t
    (executeScalar (siteAt 87).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 89) else m) := by
  let m := prepared c.base 87 t
  have cur : m.regs.get? .PC = some (sitePC c.base 87) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 87 + sign_extend (m := 64) (8#13) = sitePC c.base 89 := by
    change c.base + 348#64 + (8#64) = c.base + 356#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 89) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 356 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 0) true x 0#64 _ _ (8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump25 (e : Boundary c p s) (l : Live c p s t 25) :
    (executeScalar (siteAt 25).scalar).run (prepared c.base 25 t) = .ok (.Retire_Success ())
      (put (prepared c.base 25 t) .nextPC (sitePC c.base 12)) := by
  have cur : (prepared c.base 25 t).regs.get? .PC = some (sitePC c.base 25) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (2097100#21) = sitePC c.base 12 := by
    change c.base + 100#64 + (18446744073709551564#64) = c.base + 48#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2097100#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 48 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump44 (e : Boundary c p s) (l : Live c p s t 44) :
    (executeScalar (siteAt 44).scalar).run (prepared c.base 44 t) = .ok (.Retire_Success ())
      (put (prepared c.base 44 t) .nextPC (sitePC c.base 49)) := by
  have cur : (prepared c.base 44 t).regs.get? .PC = some (sitePC c.base 44) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 44 + sign_extend (m := 64) (20#21) = sitePC c.base 49 := by
    change c.base + 176#64 + (20#64) = c.base + 196#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (20#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide))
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

theorem jump66 (e : Boundary c p s) (l : Live c p s t 66) :
    (executeScalar (siteAt 66).scalar).run (prepared c.base 66 t) = .ok (.Retire_Success ())
      (put (prepared c.base 66 t) .nextPC (sitePC c.base 69)) := by
  have cur : (prepared c.base 66 t).regs.get? .PC = some (sitePC c.base 66) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 66 + sign_extend (m := 64) (12#21) = sitePC c.base 69 := by
    change c.base + 264#64 + (12#64) = c.base + 276#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (12#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 276 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump70 (e : Boundary c p s) (l : Live c p s t 70) :
    (executeScalar (siteAt 70).scalar).run (prepared c.base 70 t) = .ok (.Retire_Success ())
      (put (prepared c.base 70 t) .nextPC (sitePC c.base 78)) := by
  have cur : (prepared c.base 70 t).regs.get? .PC = some (sitePC c.base 70) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 70 + sign_extend (m := 64) (32#21) = sitePC c.base 78 := by
    change c.base + 280#64 + (32#64) = c.base + 312#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (32#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 312 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump72 (e : Boundary c p s) (l : Live c p s t 72) :
    (executeScalar (siteAt 72).scalar).run (prepared c.base 72 t) = .ok (.Retire_Success ())
      (put (prepared c.base 72 t) .nextPC (sitePC c.base 74)) := by
  have cur : (prepared c.base 72 t).regs.get? .PC = some (sitePC c.base 72) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 72 + sign_extend (m := 64) (8#21) = sitePC c.base 74 := by
    change c.base + 288#64 + (8#64) = c.base + 296#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (8#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 296 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump85 (e : Boundary c p s) (l : Live c p s t 85) :
    (executeScalar (siteAt 85).scalar).run (prepared c.base 85 t) = .ok (.Retire_Success ())
      (put (prepared c.base 85 t) .nextPC (sitePC c.base 10)) := by
  have cur : (prepared c.base 85 t).regs.get? .PC = some (sitePC c.base 85) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 85 + sign_extend (m := 64) (2096852#21) = sitePC c.base 10 := by
    change c.base + 340#64 + (18446744073709551316#64) = c.base + 40#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2096852#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 40 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


end Libp2p.CtlExtensions.RISCV64
