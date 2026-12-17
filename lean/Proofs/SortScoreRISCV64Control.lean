import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.SortScoreRISCV64Recorded
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.SortScore.RISCV64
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

variable {i j : Fin 66}

def redirect (b : Address) (i j : Fin 66) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 66) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 66) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 66) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch2 (e : Boundary c p s) (l : Live c p s t 2) {x : Address}
    (left : t.regs.get? .x13 = some x) {y : Address} (right : t.regs.get? .x11 = some y) :
    let m := prepared c.base 2 t
    (executeScalar (siteAt 2).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 64) else m) := by
  let m := prepared c.base 2 t
  have cur : m.regs.get? .PC = some (sitePC c.base 2) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 2 + sign_extend (m := 64) (248#13) = sitePC c.base 64 := by
    change c.base + 8#64 + (248#64) = c.base + 256#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 64) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 256 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg11 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 13) (.Regidx 11) 248 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

theorem branch12 (e : Boundary c p s) (l : Live c p s t 12) {x : Address}
    (left : t.regs.get? .x16 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 12 t
    (executeScalar (siteAt 12).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 18) else m) := by
  let m := prepared c.base 12 t
  have cur : m.regs.get? .PC = some (sitePC c.base 12) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 12 + sign_extend (m := 64) (24#13) = sitePC c.base 18 := by
    change c.base + 48#64 + (24#64) = c.base + 72#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 18) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 72 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 16) (.Regidx 6) 24 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 25) else m) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (40#13) = sitePC c.base 25 := by
    change c.base + 60#64 + (40#64) = c.base + 100#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 25) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 100 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 6) (.Regidx 16) 40 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch20 (e : Boundary c p s) (l : Live c p s t 20) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 20 t
    (executeScalar (siteAt 20).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 25) else m) := by
  let m := prepared c.base 20 t
  have cur : m.regs.get? .PC = some (sitePC c.base 20) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 20 + sign_extend (m := 64) (20#13) = sitePC c.base 25 := by
    change c.base + 80#64 + (20#64) = c.base + 100#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 25) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 100 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 6) (.Regidx 16) 20 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch27 (e : Boundary c p s) (l : Live c p s t 27) {x : Address}
    (left : t.regs.get? .x14 = some x)  :
    let m := prepared c.base 27 t
    (executeScalar (siteAt 27).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 59) else m) := by
  let m := prepared c.base 27 t
  have cur : m.regs.get? .PC = some (sitePC c.base 27) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 27 + sign_extend (m := 64) (128#13) = sitePC c.base 59 := by
    change c.base + 108#64 + (128#64) = c.base + 236#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 59) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 236 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) true x 0#64 _ _ (128#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test,← BitVec.lt_def] using ex

theorem branch38 (e : Boundary c p s) (l : Live c p s t 38) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x6 = some y) :
    let m := prepared c.base 38 t
    (executeScalar (siteAt 38).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 44) else m) := by
  let m := prepared c.base 38 t
  have cur : m.regs.get? .PC = some (sitePC c.base 38) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 38 + sign_extend (m := 64) (24#13) = sitePC c.base 44 := by
    change c.base + 152#64 + (24#64) = c.base + 176#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 44) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 176 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg6 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 17) (.Regidx 6) 24 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch41 (e : Boundary c p s) (l : Live c p s t 41) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 41 t
    (executeScalar (siteAt 41).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 41 t
  have cur : m.regs.get? .PC = some (sitePC c.base 41) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 41 + sign_extend (m := 64) (40#13) = sitePC c.base 51 := by
    change c.base + 164#64 + (40#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 6) (.Regidx 17) 40 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch46 (e : Boundary c p s) (l : Live c p s t 46) {x : Address}
    (left : t.regs.get? .x6 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 46 t
    (executeScalar (siteAt 46).scalar).run m = .ok (.Retire_Success ())
      (if x < y then put m .nextPC (sitePC c.base 51) else m) := by
  let m := prepared c.base 46 t
  have cur : m.regs.get? .PC = some (sitePC c.base 46) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 46 + sign_extend (m := 64) (20#13) = sitePC c.base 51 := by
    change c.base + 184#64 + (20#64) = c.base + 204#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 51) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 204 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg6 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 6) (.Regidx 17) 20 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x < y <;> simpa [test,← BitVec.lt_def] using ex

theorem branch52 (e : Boundary c p s) (l : Live c p s t 52) {x : Address}
    (left : t.regs.get? .x17 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 52 t
    (executeScalar (siteAt 52).scalar).run m = .ok (.Retire_Success ())
      (if ¬x < y then put m .nextPC (sitePC c.base 59) else m) := by
  let m := prepared c.base 52 t
  have cur : m.regs.get? .PC = some (sitePC c.base 52) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 52 + sign_extend (m := 64) (28#13) = sitePC c.base 59 := by
    change c.base + 208#64 + (28#64) = c.base + 236#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 59) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 236 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg17 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := KeepOutbound.RISCV64.execute_bgeu m _ x y (.Regidx 17) (.Regidx 16) 28 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  simpa only [BitVec.lt_def,Nat.not_lt] using ex

private theorem execute_jump (s : Machine) (pc next target : Address) (imm : BitVec 21)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + sign_extend (m := 64) imm = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump17 (e : Boundary c p s) (l : Live c p s t 17) :
    (executeScalar (siteAt 17).scalar).run (prepared c.base 17 t) = .ok (.Retire_Success ())
      (put (prepared c.base 17 t) .nextPC (sitePC c.base 26)) := by
  have cur : (prepared c.base 17 t).regs.get? .PC = some (sitePC c.base 17) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (36#21) = sitePC c.base 26 := by
    change c.base + 68#64 + (36#64) = c.base + 104#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (36#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 104 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump24 (e : Boundary c p s) (l : Live c p s t 24) :
    (executeScalar (siteAt 24).scalar).run (prepared c.base 24 t) = .ok (.Retire_Success ())
      (put (prepared c.base 24 t) .nextPC (sitePC c.base 26)) := by
  have cur : (prepared c.base 24 t).regs.get? .PC = some (sitePC c.base 24) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 24 + sign_extend (m := 64) (8#21) = sitePC c.base 26 := by
    change c.base + 96#64 + (8#64) = c.base + 104#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (8#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 104 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump43 (e : Boundary c p s) (l : Live c p s t 43) :
    (executeScalar (siteAt 43).scalar).run (prepared c.base 43 t) = .ok (.Retire_Success ())
      (put (prepared c.base 43 t) .nextPC (sitePC c.base 52)) := by
  have cur : (prepared c.base 43 t).regs.get? .PC = some (sitePC c.base 43) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 43 + sign_extend (m := 64) (36#21) = sitePC c.base 52 := by
    change c.base + 172#64 + (36#64) = c.base + 208#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (36#21) cur (read_put _ _ _) dest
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

theorem jump58 (e : Boundary c p s) (l : Live c p s t 58) :
    (executeScalar (siteAt 58).scalar).run (prepared c.base 58 t) = .ok (.Retire_Success ())
      (put (prepared c.base 58 t) .nextPC (sitePC c.base 27)) := by
  have cur : (prepared c.base 58 t).regs.get? .PC = some (sitePC c.base 58) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 58 + sign_extend (m := 64) (2097028#21) = sitePC c.base 27 := by
    change c.base + 232#64 + (18446744073709551492#64) = c.base + 108#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2097028#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 108 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

theorem jump63 (e : Boundary c p s) (l : Live c p s t 63) :
    (executeScalar (siteAt 63).scalar).run (prepared c.base 63 t) = .ok (.Retire_Success ())
      (put (prepared c.base 63 t) .nextPC (sitePC c.base 2)) := by
  have cur : (prepared c.base 63 t).regs.get? .PC = some (sitePC c.base 63) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 63 + sign_extend (m := 64) (2096908#21) = sitePC c.base 2 := by
    change c.base + 252#64 + (18446744073709551372#64) = c.base + 8#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ (2096908#21) cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 8 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

end Libp2p.SortScore.RISCV64
