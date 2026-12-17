import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.CtlIdontwantRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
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

variable {i j : Fin 120}

def redirect (b : Address) (i j : Fin 120) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 120) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 120) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 120) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch1 (e : Boundary c p s) (l : Live c p s t 1) {x : Address}
    (left : t.regs.get? .x16 = some x)  :
    let m := prepared c.base 1 t
    (executeScalar (siteAt 1).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 118) else m) := by
  let m := prepared c.base 1 t
  have cur : m.regs.get? .PC = some (sitePC c.base 1) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 1 + sign_extend (m := 64) (468#13) = sitePC c.base 118 := by
    change c.base + 4#64 + (468#64) = c.base + 472#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 118) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 472 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (468#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch4 (e : Boundary c p s) (l : Live c p s t 4) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 4 t
    (executeScalar (siteAt 4).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 118) else m) := by
  let m := prepared c.base 4 t
  have cur : m.regs.get? .PC = some (sitePC c.base 4) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 4 + sign_extend (m := 64) (456#13) = sitePC c.base 118 := by
    change c.base + 16#64 + (456#64) = c.base + 472#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 118) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 472 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 16) (.Regidx 17) 456 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch8 (e : Boundary c p s) (l : Live c p s t 8) {x : Address}
    (left : t.regs.get? .x16 = some x)  :
    let m := prepared c.base 8 t
    (executeScalar (siteAt 8).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 118) else m) := by
  let m := prepared c.base 8 t
  have cur : m.regs.get? .PC = some (sitePC c.base 8) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 8 + sign_extend (m := 64) (440#13) = sitePC c.base 118 := by
    change c.base + 32#64 + (440#64) = c.base + 472#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 118) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 472 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (440#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch14 (e : Boundary c p s) (l : Live c p s t 14) {x : Address}
    (left : t.regs.get? .x28 = some x)  :
    let m := prepared c.base 14 t
    (executeScalar (siteAt 14).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 78) else m) := by
  let m := prepared c.base 14 t
  have cur : m.regs.get? .PC = some (sitePC c.base 14) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 14 + sign_extend (m := 64) (256#13) = sitePC c.base 78 := by
    change c.base + 56#64 + (256#64) = c.base + 312#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 78) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 312 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 0) true x 0#64 _ _ (256#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch17 (e : Boundary c p s) (l : Live c p s t 17) {x : Address}
    (left : t.regs.get? .x13 = some x) {y : Address} (right : t.regs.get? .x28 = some y) :
    let m := prepared c.base 17 t
    (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 17 t
  have cur : m.regs.get? .PC = some (sitePC c.base 17) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (236#13) = sitePC c.base 76 := by
    change c.base + 68#64 + (236#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg28 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 13) (.Regidx 28) 236 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch22 (e : Boundary c p s) (l : Live c p s t 22) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 22 t
    (executeScalar (siteAt 22).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 31) else m) := by
  let m := prepared c.base 22 t
  have cur : m.regs.get? .PC = some (sitePC c.base 22) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 22 + sign_extend (m := 64) (36#13) = sitePC c.base 31 := by
    change c.base + 88#64 + (36#64) = c.base + 124#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 31) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 124 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 5) true x y _ _ (36#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch28 (e : Boundary c p s) (l : Live c p s t 28) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 28 t
    (executeScalar (siteAt 28).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 32) else m) := by
  let m := prepared c.base 28 t
  have cur : m.regs.get? .PC = some (sitePC c.base 28) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 28 + sign_extend (m := 64) (16#13) = sitePC c.base 32 := by
    change c.base + 112#64 + (16#64) = c.base + 128#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 32) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 128 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 5) 16 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch31 (e : Boundary c p s) (l : Live c p s t 31) {x : Address}
    (left : t.regs.get? .x16 = some x)  :
    let m := prepared c.base 31 t
    (executeScalar (siteAt 31).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 31 t
  have cur : m.regs.get? .PC = some (sitePC c.base 31) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 31 + sign_extend (m := 64) (180#13) = sitePC c.base 76 := by
    change c.base + 124#64 + (180#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) false x 0#64 _ _ (180#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch32 (e : Boundary c p s) (l : Live c p s t 32) {x : Address}
    (left : t.regs.get? .x29 = some x)  :
    let m := prepared c.base 32 t
    (executeScalar (siteAt 32).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 64) else m) := by
  let m := prepared c.base 32 t
  have cur : m.regs.get? .PC = some (sitePC c.base 32) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 32 + sign_extend (m := 64) (128#13) = sitePC c.base 64 := by
    change c.base + 128#64 + (128#64) = c.base + 256#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 64) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 256 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg29 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 29) (.Regidx 0) false x 0#64 _ _ (128#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch34 (e : Boundary c p s) (l : Live c p s t 34) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 34 t
    (executeScalar (siteAt 34).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 34 t
  have cur : m.regs.get? .PC = some (sitePC c.base 34) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 34 + sign_extend (m := 64) (168#13) = sitePC c.base 76 := by
    change c.base + 136#64 + (168#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 15) (.Regidx 5) 168 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch38 (e : Boundary c p s) (l : Live c p s t 38) {x : Address}
    (left : t.regs.get? .x16 = some x)  :
    let m := prepared c.base 38 t
    (executeScalar (siteAt 38).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 15) else m) := by
  let m := prepared c.base 38 t
  have cur : m.regs.get? .PC = some (sitePC c.base 38) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 38 + sign_extend (m := 64) (8100#13) = sitePC c.base 15 := by
    change c.base + 152#64 + (18446744073709551524#64) = c.base + 60#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 15) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 60 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (8100#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch40 (e : Boundary c p s) (l : Live c p s t 40) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 40 t
    (executeScalar (siteAt 40).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 15) else m) := by
  let m := prepared c.base 40 t
  have cur : m.regs.get? .PC = some (sitePC c.base 40) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 40 + sign_extend (m := 64) (8092#13) = sitePC c.base 15 := by
    change c.base + 160#64 + (18446744073709551516#64) = c.base + 60#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 15) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 60 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) true x y _ _ (8092#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch42 (e : Boundary c p s) (l : Live c p s t 42) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 42 t
    (executeScalar (siteAt 42).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 50) else m) := by
  let m := prepared c.base 42 t
  have cur : m.regs.get? .PC = some (sitePC c.base 42) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 42 + sign_extend (m := 64) (32#13) = sitePC c.base 50 := by
    change c.base + 168#64 + (32#64) = c.base + 200#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 50) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 200 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) true x y _ _ (32#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch44 (e : Boundary c p s) (l : Live c p s t 44) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 44 t
    (executeScalar (siteAt 44).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 44 t
  have cur : m.regs.get? .PC = some (sitePC c.base 44) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 44 + sign_extend (m := 64) (128#13) = sitePC c.base 76 := by
    change c.base + 176#64 + (128#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) false x y _ _ (128#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch47 (e : Boundary c p s) (l : Live c p s t 47) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 47 t
    (executeScalar (siteAt 47).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 47 t
  have cur : m.regs.get? .PC = some (sitePC c.base 47) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 47 + sign_extend (m := 64) (116#13) = sitePC c.base 76 := by
    change c.base + 188#64 + (116#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 5) 116 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch52 (e : Boundary c p s) (l : Live c p s t 52) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 52 t
    (executeScalar (siteAt 52).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 52 t
  have cur : m.regs.get? .PC = some (sitePC c.base 52) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 52 + sign_extend (m := 64) (96#13) = sitePC c.base 76 := by
    change c.base + 208#64 + (96#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 5) 96 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch62 (e : Boundary c p s) (l : Live c p s t 62) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x28 = some y) :
    let m := prepared c.base 62 t
    (executeScalar (siteAt 62).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 56) else m) := by
  let m := prepared c.base 62 t
  have cur : m.regs.get? .PC = some (sitePC c.base 62) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 62 + sign_extend (m := 64) (8168#13) = sitePC c.base 56 := by
    change c.base + 248#64 + (18446744073709551592#64) = c.base + 224#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 56) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 224 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg28 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 28) false x y _ _ (8168#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch66 (e : Boundary c p s) (l : Live c p s t 66) {x : Address}
    (left : t.regs.get? .x16 = some x)  :
    let m := prepared c.base 66 t
    (executeScalar (siteAt 66).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 72) else m) := by
  let m := prepared c.base 66 t
  have cur : m.regs.get? .PC = some (sitePC c.base 66) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 66 + sign_extend (m := 64) (24#13) = sitePC c.base 72 := by
    change c.base + 264#64 + (24#64) = c.base + 288#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 72) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (24#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch68 (e : Boundary c p s) (l : Live c p s t 68) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 68 t
    (executeScalar (siteAt 68).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 76) else m) := by
  let m := prepared c.base 68 t
  have cur : m.regs.get? .PC = some (sitePC c.base 68) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 68 + sign_extend (m := 64) (32#13) = sitePC c.base 76 := by
    change c.base + 272#64 + (32#64) = c.base + 304#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 76) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 304 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 15) 32 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch84 (e : Boundary c p s) (l : Live c p s t 84) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 84 t
    (executeScalar (siteAt 84).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 118) else m) := by
  let m := prepared c.base 84 t
  have cur : m.regs.get? .PC = some (sitePC c.base 84) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 84 + sign_extend (m := 64) (136#13) = sitePC c.base 118 := by
    change c.base + 336#64 + (136#64) = c.base + 472#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 118) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 472 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 5) false x y _ _ (136#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch86 (e : Boundary c p s) (l : Live c p s t 86) {x : Address}
    (left : t.regs.get? .x29 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 86 t
    (executeScalar (siteAt 86).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 115) else m) := by
  let m := prepared c.base 86 t
  have cur : m.regs.get? .PC = some (sitePC c.base 86) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 86 + sign_extend (m := 64) (116#13) = sitePC c.base 115 := by
    change c.base + 344#64 + (116#64) = c.base + 460#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 115) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 460 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg29 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 29) (.Regidx 5) false x y _ _ (116#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch92 (e : Boundary c p s) (l : Live c p s t 92) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 92 t
    (executeScalar (siteAt 92).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 113) else m) := by
  let m := prepared c.base 92 t
  have cur : m.regs.get? .PC = some (sitePC c.base 92) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 92 + sign_extend (m := 64) (84#13) = sitePC c.base 113 := by
    change c.base + 368#64 + (84#64) = c.base + 452#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 113) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 452 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 16) (.Regidx 5) 84 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch99 (e : Boundary c p s) (l : Live c p s t 99) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 99 t
    (executeScalar (siteAt 99).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 101) else m) := by
  let m := prepared c.base 99 t
  have cur : m.regs.get? .PC = some (sitePC c.base 99) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 99 + sign_extend (m := 64) (8#13) = sitePC c.base 101 := by
    change c.base + 396#64 + (8#64) = c.base + 404#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 101) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 404 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) false x y _ _ (8#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch112 (e : Boundary c p s) (l : Live c p s t 112) {x : Address}
    (left : t.regs.get? .x15 = some x)  :
    let m := prepared c.base 112 t
    (executeScalar (siteAt 112).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 106) else m) := by
  let m := prepared c.base 112 t
  have cur : m.regs.get? .PC = some (sitePC c.base 112) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 112 + sign_extend (m := 64) (8168#13) = sitePC c.base 106 := by
    change c.base + 448#64 + (18446744073709551592#64) = c.base + 424#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 106) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 424 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 0) false x 0#64 _ _ (8168#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch114 (e : Boundary c p s) (l : Live c p s t 114) {x : Address}
    (left : t.regs.get? .x16 = some x)  :
    let m := prepared c.base 114 t
    (executeScalar (siteAt 114).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 118) else m) := by
  let m := prepared c.base 114 t
  have cur : m.regs.get? .PC = some (sitePC c.base 114) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 114 + sign_extend (m := 64) (16#13) = sitePC c.base 118 := by
    change c.base + 456#64 + (16#64) = c.base + 472#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 118) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 472 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (16#13)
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


theorem jump30 (e : Boundary c p s) (l : Live c p s t 30) :
    (executeScalar (siteAt 30).scalar).run (prepared c.base 30 t) = .ok (.Retire_Success ())
      (put (prepared c.base 30 t) .nextPC (sitePC c.base 17)) := by
  have cur : (prepared c.base 30 t).regs.get? .PC = some (sitePC c.base 30) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 30 + sign_extend (m := 64) (2097100#21) = sitePC c.base 17 := by
    change c.base + 120#64 + (18446744073709551564#64) = c.base + 68#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2097100#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 68 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump49 (e : Boundary c p s) (l : Live c p s t 49) :
    (executeScalar (siteAt 49).scalar).run (prepared c.base 49 t) = .ok (.Retire_Success ())
      (put (prepared c.base 49 t) .nextPC (sitePC c.base 54)) := by
  have cur : (prepared c.base 49 t).regs.get? .PC = some (sitePC c.base 49) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 49 + sign_extend (m := 64) (20#21) = sitePC c.base 54 := by
    change c.base + 196#64 + (20#64) = c.base + 216#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (20#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 216 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump63 (e : Boundary c p s) (l : Live c p s t 63) :
    (executeScalar (siteAt 63).scalar).run (prepared c.base 63 t) = .ok (.Retire_Success ())
      (put (prepared c.base 63 t) .nextPC (sitePC c.base 72)) := by
  have cur : (prepared c.base 63 t).regs.get? .PC = some (sitePC c.base 63) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 63 + sign_extend (m := 64) (36#21) = sitePC c.base 72 := by
    change c.base + 252#64 + (36#64) = c.base + 288#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (36#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 288 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump71 (e : Boundary c p s) (l : Live c p s t 71) :
    (executeScalar (siteAt 71).scalar).run (prepared c.base 71 t) = .ok (.Retire_Success ())
      (put (prepared c.base 71 t) .nextPC (sitePC c.base 74)) := by
  have cur : (prepared c.base 71 t).regs.get? .PC = some (sitePC c.base 71) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 71 + sign_extend (m := 64) (12#21) = sitePC c.base 74 := by
    change c.base + 284#64 + (12#64) = c.base + 296#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (12#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 296 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump75 (e : Boundary c p s) (l : Live c p s t 75) :
    (executeScalar (siteAt 75).scalar).run (prepared c.base 75 t) = .ok (.Retire_Success ())
      (put (prepared c.base 75 t) .nextPC (sitePC c.base 83)) := by
  have cur : (prepared c.base 75 t).regs.get? .PC = some (sitePC c.base 75) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 75 + sign_extend (m := 64) (32#21) = sitePC c.base 83 := by
    change c.base + 300#64 + (32#64) = c.base + 332#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (32#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 332 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump77 (e : Boundary c p s) (l : Live c p s t 77) :
    (executeScalar (siteAt 77).scalar).run (prepared c.base 77 t) = .ok (.Retire_Success ())
      (put (prepared c.base 77 t) .nextPC (sitePC c.base 79)) := by
  have cur : (prepared c.base 77 t).regs.get? .PC = some (sitePC c.base 77) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 77 + sign_extend (m := 64) (8#21) = sitePC c.base 79 := by
    change c.base + 308#64 + (8#64) = c.base + 316#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (8#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 316 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump117 (e : Boundary c p s) (l : Live c p s t 117) :
    (executeScalar (siteAt 117).scalar).run (prepared c.base 117 t) = .ok (.Retire_Success ())
      (put (prepared c.base 117 t) .nextPC (sitePC c.base 15)) := by
  have cur : (prepared c.base 117 t).regs.get? .PC = some (sitePC c.base 117) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 117 + sign_extend (m := 64) (2096744#21) = sitePC c.base 15 := by
    change c.base + 468#64 + (18446744073709551208#64) = c.base + 60#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2096744#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 60 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


end Libp2p.CtlIdontwant.RISCV64
