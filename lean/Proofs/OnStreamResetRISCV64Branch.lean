import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnStreamResetRISCV64Recorded

noncomputable section
namespace Libp2p.OnStreamReset.RISCV64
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



variable {i j : Fin 32}

def redirect (b : Address) (i j : Fin 32) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 32) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 32) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 32) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next


theorem branch6 (e : Boundary c p s) (l : Live c p s t 6) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 6 t
    (executeScalar (siteAt 6).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then m else put m .nextPC (sitePC c.base 28)) := by
  let m := prepared c.base 6 t
  have cur : m.regs.get? .PC = some (sitePC c.base 6) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 6 + sign_extend (m := 64) (78#13) = sitePC c.base 28 := by
    change c.base + 16#64 + (78#64) = c.base + 94#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 28) 0 = 0#1 := e.childResumeEven
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := MuxRst.RISCV64.execute_bgeu m _ x y (.Regidx 15) (.Regidx 16) 78 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch16 (e : Boundary c p s) (l : Live c p s t 16) {x : Address}
    (left : t.regs.get? .x5 = some x) {y : Address} (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 16 t
    (executeScalar (siteAt 16).scalar).run m = .ok (.Retire_Success ())
      (if x = y then m else put m .nextPC (sitePC c.base 28)) := by
  let m := prepared c.base 16 t
  have cur : m.regs.get? .PC = some (sitePC c.base 16) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 16 + sign_extend (m := 64) (42#13) = sitePC c.base 28 := by
    change c.base + 52#64 + (42#64) = c.base + 94#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 28) 0 = 0#1 := e.childResumeEven
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg5 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 5) (.Regidx 14) false x y _ _ (42#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch18 (e : Boundary c p s) (l : Live c p s t 18) {x : Address}
    (left : t.regs.get? .x28 = some x) :
    let m := prepared c.base 18 t
    (executeScalar (siteAt 18).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 28) else m) := by
  let m := prepared c.base 18 t
  have cur : m.regs.get? .PC = some (sitePC c.base 18) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 18 + sign_extend (m := 64) (34#13) = sitePC c.base 28 := by
    change c.base + 60#64 + (34#64) = c.base + 94#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 28) 0 = 0#1 := e.childResumeEven
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 0) true x 0#64 _ _ (34#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) {x : Address}
    (left : t.regs.get? .x28 = some x) {y : Address} (right : t.regs.get? .x29 = some y) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (if x = y then m else put m .nextPC (sitePC c.base 28)) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (24#13) = sitePC c.base 28 := by
    change c.base + 70#64 + (24#64) = c.base + 94#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 28) 0 = 0#1 := e.childResumeEven
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg28 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg29 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 28) (.Regidx 29) false x y _ _ (24#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch24 (e : Boundary c p s) (l : Live c p s t 24) {x : Address}
    (left : t.regs.get? .x29 = some x) :
    let m := prepared c.base 24 t
    (executeScalar (siteAt 24).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 28) else m) := by
  let m := prepared c.base 24 t
  have cur : m.regs.get? .PC = some (sitePC c.base 24) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 24 + sign_extend (m := 64) (12#13) = sitePC c.base 28 := by
    change c.base + 82#64 + (12#64) = c.base + 94#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 28) 0 = 0#1 := e.childResumeEven
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg29 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 29) (.Regidx 0) true x 0#64 _ _ (12#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

end Libp2p.OnStreamReset.RISCV64
