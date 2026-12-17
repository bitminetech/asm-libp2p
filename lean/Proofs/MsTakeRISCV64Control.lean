import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.MsTakeRISCV64Frame
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.MsTake.RISCV64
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

variable {i j : Fin 56}

def redirect (b : Address) (i j : Fin 56) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 56) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 56) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 56) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch8 (e : Boundary c p s) (l : Live c p s t 8) {x : Address}
    (left : t.regs.get? .x13 = some x) {y : Address} (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 8 t
    (executeScalar (siteAt 8).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 49) else m) := by
  let m := prepared c.base 8 t
  have cur : m.regs.get? .PC = some (sitePC c.base 8) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 8 + sign_extend (m := 64) (164#13) = sitePC c.base 49 := by
    change c.base + 32#64 + (164#64) = c.base + 196#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 49) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 196 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 13) (.Regidx 15) 164 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch9 (e : Boundary c p s) (l : Live c p s t 9) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 9 t
    (executeScalar (siteAt 9).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 9 t
  have cur : m.regs.get? .PC = some (sitePC c.base 9) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 9 + sign_extend (m := 64) (168#13) = sitePC c.base 51 := by
    change c.base + 36#64 + (168#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 14) (.Regidx 16) 168 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch20 (e : Boundary c p s) (l : Live c p s t 20) {x : Address}
    (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 20 t
    (executeScalar (siteAt 20).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 8) else m) := by
  let m := prepared c.base 20 t
  have cur : m.regs.get? .PC = some (sitePC c.base 20) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 20 + sign_extend (m := 64) (8144#13) = sitePC c.base 8 := by
    change c.base + 80#64 + (18446744073709551568#64) = c.base + 32#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 8) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 32 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 5) (.Regidx 14) 8144 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch24 (e : Boundary c p s) (l : Live c p s t 24) {x : Address}
    (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x29 = some y) :
    let m := prepared c.base 24 t
    (executeScalar (siteAt 24).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 32) else m) := by
  let m := prepared c.base 24 t
  have cur : m.regs.get? .PC = some (sitePC c.base 24) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 24 + sign_extend (m := 64) (32#13) = sitePC c.base 32 := by
    change c.base + 96#64 + (32#64) = c.base + 128#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 32) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 128 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg29 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 29) true x y _ _ (32#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch30 (e : Boundary c p s) (l : Live c p s t 30) {x : Address}
    (left : t.regs.get? .x28 = some x) :
    let m := prepared c.base 30 t
    (executeScalar (siteAt 30).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 20) else m) := by
  let m := prepared c.base 30 t
  have cur : m.regs.get? .PC = some (sitePC c.base 30) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 30 + sign_extend (m := 64) (8152#13) = sitePC c.base 20 := by
    change c.base + 120#64 + (18446744073709551576#64) = c.base + 80#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 20) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 80 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 0) false x 0#64 _ _ (8152#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch32 (e : Boundary c p s) (l : Live c p s t 32) {x : Address}
    (left : t.regs.get? .x28 = some x) :
    let m := prepared c.base 32 t
    (executeScalar (siteAt 32).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 38) else m) := by
  let m := prepared c.base 32 t
  have cur : m.regs.get? .PC = some (sitePC c.base 32) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 32 + sign_extend (m := 64) (24#13) = sitePC c.base 38 := by
    change c.base + 128#64 + (24#64) = c.base + 152#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 38) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 0) true x 0#64 _ _ (24#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch35 (e : Boundary c p s) (l : Live c p s t 35) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x30 = some y) :
    let m := prepared c.base 35 t
    (executeScalar (siteAt 35).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 35 t
  have cur : m.regs.get? .PC = some (sitePC c.base 35) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 35 + sign_extend (m := 64) (64#13) = sitePC c.base 51 := by
    change c.base + 140#64 + (64#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg30 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 30) false x y _ _ (64#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch36 (e : Boundary c p s) (l : Live c p s t 36) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x29 = some y) :
    let m := prepared c.base 36 t
    (executeScalar (siteAt 36).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 8) else m) := by
  let m := prepared c.base 36 t
  have cur : m.regs.get? .PC = some (sitePC c.base 36) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 36 + sign_extend (m := 64) (8080#13) = sitePC c.base 8 := by
    change c.base + 144#64 + (18446744073709551504#64) = c.base + 32#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 8) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 32 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg29 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 29) true x y _ _ (8080#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch38 (e : Boundary c p s) (l : Live c p s t 38) {x : Address}
    (left : t.regs.get? .x7 = some x) :
    let m := prepared c.base 38 t
    (executeScalar (siteAt 38).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 38 t
  have cur : m.regs.get? .PC = some (sitePC c.base 38) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 38 + sign_extend (m := 64) (52#13) = sitePC c.base 51 := by
    change c.base + 152#64 + (52#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 7) (.Regidx 0) true x 0#64 _ _ (52#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch40 (e : Boundary c p s) (l : Live c p s t 40) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 40 t
    (executeScalar (siteAt 40).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 40 t
  have cur : m.regs.get? .PC = some (sitePC c.base 40) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 40 + sign_extend (m := 64) (44#13) = sitePC c.base 51 := by
    change c.base + 160#64 + (44#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 28) (.Regidx 7) 44 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch42 (e : Boundary c p s) (l : Live c p s t 42) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x28 = some y) :
    let m := prepared c.base 42 t
    (executeScalar (siteAt 42).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 8) else m) := by
  let m := prepared c.base 42 t
  have cur : m.regs.get? .PC = some (sitePC c.base 42) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 42 + sign_extend (m := 64) (8056#13) = sitePC c.base 8 := by
    change c.base + 168#64 + (18446744073709551480#64) = c.base + 32#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 8) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 32 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg28 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 14) (.Regidx 28) 8056 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch46 (e : Boundary c p s) (l : Live c p s t 46) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x29 = some y) :
    let m := prepared c.base 46 t
    (executeScalar (siteAt 46).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 46 t
  have cur : m.regs.get? .PC = some (sitePC c.base 46) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 46 + sign_extend (m := 64) (20#13) = sitePC c.base 51 := by
    change c.base + 184#64 + (20#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg29 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 29) false x y _ _ (20#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x ≠ y <;> simpa [test,← BitVec.lt_def] using ex

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump31 (e : Boundary c p s) (l : Live c p s t 31) :
    (executeScalar (siteAt 31).scalar).run (prepared c.base 31 t) = .ok (.Retire_Success ())
      (put (prepared c.base 31 t) .nextPC (sitePC c.base 38)) := by
  have cur : (prepared c.base 31 t).regs.get? .PC = some (sitePC c.base 31) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 31 + sign_extend (m := 64) (28#21) = sitePC c.base 38 := by
    change c.base + 124#64 + (28#64) = c.base + 152#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (28#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 152 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump37 (e : Boundary c p s) (l : Live c p s t 37) :
    (executeScalar (siteAt 37).scalar).run (prepared c.base 37 t) = .ok (.Retire_Success ())
      (put (prepared c.base 37 t) .nextPC (sitePC c.base 51)) := by
  have cur : (prepared c.base 37 t).regs.get? .PC = some (sitePC c.base 37) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 37 + sign_extend (m := 64) (56#21) = sitePC c.base 51 := by
    change c.base + 148#64 + (56#64) = c.base + 204#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (56#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump48 (e : Boundary c p s) (l : Live c p s t 48) :
    (executeScalar (siteAt 48).scalar).run (prepared c.base 48 t) = .ok (.Retire_Success ())
      (put (prepared c.base 48 t) .nextPC (sitePC c.base 52)) := by
  have cur : (prepared c.base 48 t).regs.get? .PC = some (sitePC c.base 48) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 48 + sign_extend (m := 64) (16#21) = sitePC c.base 52 := by
    change c.base + 192#64 + (16#64) = c.base + 208#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (16#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 208 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump50 (e : Boundary c p s) (l : Live c p s t 50) :
    (executeScalar (siteAt 50).scalar).run (prepared c.base 50 t) = .ok (.Retire_Success ())
      (put (prepared c.base 50 t) .nextPC (sitePC c.base 52)) := by
  have cur : (prepared c.base 50 t).regs.get? .PC = some (sitePC c.base 50) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 50 + sign_extend (m := 64) (8#21) = sitePC c.base 52 := by
    change c.base + 200#64 + (8#64) = c.base + 208#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (8#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 208 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1


end Libp2p.MsTake.RISCV64
