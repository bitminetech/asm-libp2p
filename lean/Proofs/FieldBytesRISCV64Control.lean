import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.FieldBytesRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.FieldBytes.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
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

variable {i j : Fin 92}

def redirect (b : Address) (i j : Fin 92) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 92) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 92) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 92) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch5 (e : Boundary c p s) (l : Live c p s t 5) {x : Address}
    (left : t.regs.get? .x28 = some x) :
    let m := prepared c.base 5 t
    (executeScalar (siteAt 5).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 69) else m) := by
  let m := prepared c.base 5 t
  have cur : m.regs.get? .PC = some (sitePC c.base 5) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 5 + sign_extend (m := 64) (256#13) = sitePC c.base 69 := by
    change c.base + 20#64 + (256#64) = c.base + 276#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 69) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 276 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 0) true x 0#64 _ _ (256#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch8 (e : Boundary c p s) (l : Live c p s t 8) {x : Address}
    (left : t.regs.get? .x13 = some x) {y : Address} (right : t.regs.get? .x28 = some y) :
    let m := prepared c.base 8 t
    (executeScalar (siteAt 8).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 67) else m) := by
  let m := prepared c.base 8 t
  have cur : m.regs.get? .PC = some (sitePC c.base 8) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 8 + sign_extend (m := 64) (236#13) = sitePC c.base 67 := by
    change c.base + 32#64 + (236#64) = c.base + 268#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 67) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg28 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 13) (.Regidx 28) 236 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch13 (e : Boundary c p s) (l : Live c p s t 13) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 13 t
    (executeScalar (siteAt 13).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 22) else m) := by
  let m := prepared c.base 13 t
  have cur : m.regs.get? .PC = some (sitePC c.base 13) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 13 + sign_extend (m := 64) (36#13) = sitePC c.base 22 := by
    change c.base + 52#64 + (36#64) = c.base + 88#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 22) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 88 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 5) true x y _ _ (36#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch19 (e : Boundary c p s) (l : Live c p s t 19) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 19 t
    (executeScalar (siteAt 19).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 23) else m) := by
  let m := prepared c.base 19 t
  have cur : m.regs.get? .PC = some (sitePC c.base 19) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 19 + sign_extend (m := 64) (16#13) = sitePC c.base 23 := by
    change c.base + 76#64 + (16#64) = c.base + 92#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 23) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 92 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 5) 16 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch22 (e : Boundary c p s) (l : Live c p s t 22) {x : Address}
    (left : t.regs.get? .x16 = some x) :
    let m := prepared c.base 22 t
    (executeScalar (siteAt 22).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 67) else m) := by
  let m := prepared c.base 22 t
  have cur : m.regs.get? .PC = some (sitePC c.base 22) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 22 + sign_extend (m := 64) (180#13) = sitePC c.base 67 := by
    change c.base + 88#64 + (180#64) = c.base + 268#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 67) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) false x 0#64 _ _ (180#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch23 (e : Boundary c p s) (l : Live c p s t 23) {x : Address}
    (left : t.regs.get? .x29 = some x) :
    let m := prepared c.base 23 t
    (executeScalar (siteAt 23).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 55) else m) := by
  let m := prepared c.base 23 t
  have cur : m.regs.get? .PC = some (sitePC c.base 23) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 23 + sign_extend (m := 64) (128#13) = sitePC c.base 55 := by
    change c.base + 92#64 + (128#64) = c.base + 220#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 55) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 220 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg29 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 29) (.Regidx 0) false x 0#64 _ _ (128#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch25 (e : Boundary c p s) (l : Live c p s t 25) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 25 t
    (executeScalar (siteAt 25).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 67) else m) := by
  let m := prepared c.base 25 t
  have cur : m.regs.get? .PC = some (sitePC c.base 25) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 25 + sign_extend (m := 64) (168#13) = sitePC c.base 67 := by
    change c.base + 100#64 + (168#64) = c.base + 268#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 67) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 15) (.Regidx 5) 168 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch29 (e : Boundary c p s) (l : Live c p s t 29) {x : Address}
    (left : t.regs.get? .x16 = some x) :
    let m := prepared c.base 29 t
    (executeScalar (siteAt 29).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 6) else m) := by
  let m := prepared c.base 29 t
  have cur : m.regs.get? .PC = some (sitePC c.base 29) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 29 + sign_extend (m := 64) (8100#13) = sitePC c.base 6 := by
    change c.base + 116#64 + (18446744073709551524#64) = c.base + 24#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 6) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 24 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (8100#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch31 (e : Boundary c p s) (l : Live c p s t 31) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 31 t
    (executeScalar (siteAt 31).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 6) else m) := by
  let m := prepared c.base 31 t
  have cur : m.regs.get? .PC = some (sitePC c.base 31) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 31 + sign_extend (m := 64) (8092#13) = sitePC c.base 6 := by
    change c.base + 124#64 + (18446744073709551516#64) = c.base + 24#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 6) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 24 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) true x y _ _ (8092#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch33 (e : Boundary c p s) (l : Live c p s t 33) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 33 t
    (executeScalar (siteAt 33).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 41) else m) := by
  let m := prepared c.base 33 t
  have cur : m.regs.get? .PC = some (sitePC c.base 33) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 33 + sign_extend (m := 64) (32#13) = sitePC c.base 41 := by
    change c.base + 132#64 + (32#64) = c.base + 164#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 41) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 164 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) true x y _ _ (32#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch35 (e : Boundary c p s) (l : Live c p s t 35) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 35 t
    (executeScalar (siteAt 35).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 67) else m) := by
  let m := prepared c.base 35 t
  have cur : m.regs.get? .PC = some (sitePC c.base 35) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 35 + sign_extend (m := 64) (128#13) = sitePC c.base 67 := by
    change c.base + 140#64 + (128#64) = c.base + 268#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 67) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) false x y _ _ (128#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch38 (e : Boundary c p s) (l : Live c p s t 38) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 38 t
    (executeScalar (siteAt 38).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 67) else m) := by
  let m := prepared c.base 38 t
  have cur : m.regs.get? .PC = some (sitePC c.base 38) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 38 + sign_extend (m := 64) (116#13) = sitePC c.base 67 := by
    change c.base + 152#64 + (116#64) = c.base + 268#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 67) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 5) 116 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch43 (e : Boundary c p s) (l : Live c p s t 43) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 43 t
    (executeScalar (siteAt 43).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 67) else m) := by
  let m := prepared c.base 43 t
  have cur : m.regs.get? .PC = some (sitePC c.base 43) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 43 + sign_extend (m := 64) (96#13) = sitePC c.base 67 := by
    change c.base + 172#64 + (96#64) = c.base + 268#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 67) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 5) 96 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch53 (e : Boundary c p s) (l : Live c p s t 53) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x28 = some y) :
    let m := prepared c.base 53 t
    (executeScalar (siteAt 53).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 47) else m) := by
  let m := prepared c.base 53 t
  have cur : m.regs.get? .PC = some (sitePC c.base 53) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 53 + sign_extend (m := 64) (8168#13) = sitePC c.base 47 := by
    change c.base + 212#64 + (18446744073709551592#64) = c.base + 188#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 47) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 188 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg28 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 28) false x y _ _ (8168#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch57 (e : Boundary c p s) (l : Live c p s t 57) {x : Address}
    (left : t.regs.get? .x16 = some x) :
    let m := prepared c.base 57 t
    (executeScalar (siteAt 57).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 63) else m) := by
  let m := prepared c.base 57 t
  have cur : m.regs.get? .PC = some (sitePC c.base 57) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 57 + sign_extend (m := 64) (24#13) = sitePC c.base 63 := by
    change c.base + 228#64 + (24#64) = c.base + 252#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 63) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 252 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 0) true x 0#64 _ _ (24#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch59 (e : Boundary c p s) (l : Live c p s t 59) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 59 t
    (executeScalar (siteAt 59).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 67) else m) := by
  let m := prepared c.base 59 t
  have cur : m.regs.get? .PC = some (sitePC c.base 59) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 59 + sign_extend (m := 64) (32#13) = sitePC c.base 67 := by
    change c.base + 236#64 + (32#64) = c.base + 268#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 67) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 268 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 15) 32 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch75 (e : Boundary c p s) (l : Live c p s t 75) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 75 t
    (executeScalar (siteAt 75).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 86) else m) := by
  let m := prepared c.base 75 t
  have cur : m.regs.get? .PC = some (sitePC c.base 75) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 75 + sign_extend (m := 64) (44#13) = sitePC c.base 86 := by
    change c.base + 300#64 + (44#64) = c.base + 344#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 86) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 344 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 5) false x y _ _ (44#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch79 (e : Boundary c p s) (l : Live c p s t 79) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 79 t
    (executeScalar (siteAt 79).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 83) else m) := by
  let m := prepared c.base 79 t
  have cur : m.regs.get? .PC = some (sitePC c.base 79) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 79 + sign_extend (m := 64) (16#13) = sitePC c.base 83 := by
    change c.base + 316#64 + (16#64) = c.base + 332#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 83) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 332 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 5) false x y _ _ (16#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch82 (e : Boundary c p s) (l : Live c p s t 82) {x : Address}
    (left : t.regs.get? .x29 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 82 t
    (executeScalar (siteAt 82).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 88) else m) := by
  let m := prepared c.base 82 t
  have cur : m.regs.get? .PC = some (sitePC c.base 82) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 82 + sign_extend (m := 64) (24#13) = sitePC c.base 88 := by
    change c.base + 328#64 + (24#64) = c.base + 352#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 88) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 352 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg29 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 29) (.Regidx 17) true x y _ _ (24#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump21 (e : Boundary c p s) (l : Live c p s t 21) :
    (executeScalar (siteAt 21).scalar).run (prepared c.base 21 t) = .ok (.Retire_Success ())
      (put (prepared c.base 21 t) .nextPC (sitePC c.base 8)) := by
  have cur : (prepared c.base 21 t).regs.get? .PC = some (sitePC c.base 21) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (2097100#21) = sitePC c.base 8 := by
    change c.base + 84#64 + (18446744073709551564#64) = c.base + 32#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2097100#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 32 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump40 (e : Boundary c p s) (l : Live c p s t 40) :
    (executeScalar (siteAt 40).scalar).run (prepared c.base 40 t) = .ok (.Retire_Success ())
      (put (prepared c.base 40 t) .nextPC (sitePC c.base 45)) := by
  have cur : (prepared c.base 40 t).regs.get? .PC = some (sitePC c.base 40) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 40 + sign_extend (m := 64) (20#21) = sitePC c.base 45 := by
    change c.base + 160#64 + (20#64) = c.base + 180#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (20#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 180 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump54 (e : Boundary c p s) (l : Live c p s t 54) :
    (executeScalar (siteAt 54).scalar).run (prepared c.base 54 t) = .ok (.Retire_Success ())
      (put (prepared c.base 54 t) .nextPC (sitePC c.base 63)) := by
  have cur : (prepared c.base 54 t).regs.get? .PC = some (sitePC c.base 54) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 54 + sign_extend (m := 64) (36#21) = sitePC c.base 63 := by
    change c.base + 216#64 + (36#64) = c.base + 252#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (36#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 252 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump62 (e : Boundary c p s) (l : Live c p s t 62) :
    (executeScalar (siteAt 62).scalar).run (prepared c.base 62 t) = .ok (.Retire_Success ())
      (put (prepared c.base 62 t) .nextPC (sitePC c.base 65)) := by
  have cur : (prepared c.base 62 t).regs.get? .PC = some (sitePC c.base 62) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 62 + sign_extend (m := 64) (12#21) = sitePC c.base 65 := by
    change c.base + 248#64 + (12#64) = c.base + 260#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (12#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 260 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump66 (e : Boundary c p s) (l : Live c p s t 66) :
    (executeScalar (siteAt 66).scalar).run (prepared c.base 66 t) = .ok (.Retire_Success ())
      (put (prepared c.base 66 t) .nextPC (sitePC c.base 74)) := by
  have cur : (prepared c.base 66 t).regs.get? .PC = some (sitePC c.base 66) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 66 + sign_extend (m := 64) (32#21) = sitePC c.base 74 := by
    change c.base + 264#64 + (32#64) = c.base + 296#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (32#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 296 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump68 (e : Boundary c p s) (l : Live c p s t 68) :
    (executeScalar (siteAt 68).scalar).run (prepared c.base 68 t) = .ok (.Retire_Success ())
      (put (prepared c.base 68 t) .nextPC (sitePC c.base 70)) := by
  have cur : (prepared c.base 68 t).regs.get? .PC = some (sitePC c.base 68) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 68 + sign_extend (m := 64) (8#21) = sitePC c.base 70 := by
    change c.base + 272#64 + (8#64) = c.base + 280#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (8#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 280 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump85 (e : Boundary c p s) (l : Live c p s t 85) :
    (executeScalar (siteAt 85).scalar).run (prepared c.base 85 t) = .ok (.Retire_Success ())
      (put (prepared c.base 85 t) .nextPC (sitePC c.base 6)) := by
  have cur : (prepared c.base 85 t).regs.get? .PC = some (sitePC c.base 85) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 85 + sign_extend (m := 64) (2096836#21) = sitePC c.base 6 := by
    change c.base + 340#64 + (18446744073709551300#64) = c.base + 24#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2096836#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 24 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


end Libp2p.FieldBytes.RISCV64
