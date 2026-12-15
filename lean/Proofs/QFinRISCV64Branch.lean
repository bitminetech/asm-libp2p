import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.QFinRISCV64Recorded

noncomputable section
namespace Libp2p.QFin.RISCV64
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

variable {i j : Fin 25}

def redirect (b : Address) (i j : Fin 25) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 25) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 25) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 25) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch4 (e : Boundary c p s) (l : Live c p s t 4) {x : Address}
    (left : t.regs.get? .x13 = some x) {y : Address} (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 4 t
    (executeScalar (siteAt 4).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then m else put m .nextPC (sitePC c.base 21)) := by
  let m := prepared c.base 4 t
  have cur : m.regs.get? .PC = some (sitePC c.base 4) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 4 + sign_extend (m := 64) (68#13) = sitePC c.base 21 := by
    change c.base + 16#64 + (68#64) = c.base + 84#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 21) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 84 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := MuxRst.RISCV64.execute_bgeu m _ x y (.Regidx 13) (.Regidx 14) 68 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch10 (e : Boundary c p s) (l : Live c p s t 10) {x : Address}
    (left : t.regs.get? .x13 = some x) {y : Address} (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 10 t
    (executeScalar (siteAt 10).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then m else put m .nextPC (sitePC c.base 21)) := by
  let m := prepared c.base 10 t
  have cur : m.regs.get? .PC = some (sitePC c.base 10) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 10 + sign_extend (m := 64) (44#13) = sitePC c.base 21 := by
    change c.base + 40#64 + (44#64) = c.base + 84#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 21) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 84 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg13 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := MuxRst.RISCV64.execute_bgeu m _ x y (.Regidx 13) (.Regidx 14) 44 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch18 (e : Boundary c p s) (l : Live c p s t 18) {x : Address} (left : t.regs.get? .x15 = some x)  :
    let m := prepared c.base 18 t
    (executeScalar (siteAt 18).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 21) else m) := by
  let m := prepared c.base 18 t
  have cur : m.regs.get? .PC = some (sitePC c.base 18) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 18 + sign_extend (m := 64) (12#13) = sitePC c.base 21 := by
    change c.base + 72#64 + (12#64) = c.base + 84#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 21) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 84 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 0) true x 0#64 _ _ (12#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch20 (e : Boundary c p s) (l : Live c p s t 20) {x : Address} (left : t.regs.get? .x15 = some x) {y : Address}
    (right : t.regs.get? .x12 = some y) :
    let m := prepared c.base 20 t
    (executeScalar (siteAt 20).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 23) else m) := by
  let m := prepared c.base 20 t
  have cur : m.regs.get? .PC = some (sitePC c.base 20) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 20 + sign_extend (m := 64) (12#13) = sitePC c.base 23 := by
    change c.base + 80#64 + (12#64) = c.base + 92#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 23) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 92 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg12 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 12) true x y _ _ (12#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

end Libp2p.QFin.RISCV64
