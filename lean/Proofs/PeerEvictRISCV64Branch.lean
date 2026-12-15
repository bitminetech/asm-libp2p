import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.PeerEvictRISCV64Setup

noncomputable section
namespace Libp2p.PeerEvict.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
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

theorem branch7 (e : Boundary c p s) (l : Live c p s t 7) {x : Address} (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 7 t
    (executeScalar (siteAt 7).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 18) else m) := by
  let m := prepared c.base 7 t
  have cur : m.regs.get? .PC = some (sitePC c.base 7) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 7 + sign_extend (m := 64) (44#13) = sitePC c.base 18 := by
    change c.base + 28#64 + (44#64) = c.base + 72#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 18) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 72 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) true x 0#64 _ _ (44#13)
    cur lhs (by rfl) dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch12 (e : Boundary c p s) (l : Live c p s t 12) {x : Address} (left : t.regs.get? .x7 = some x) {y : Address}
    (right : t.regs.get? .x5 = some y) :
    let m := prepared c.base 12 t
    (executeScalar (siteAt 12).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ y then put m .nextPC (sitePC c.base 7) else m) := by
  let m := prepared c.base 12 t
  have cur : m.regs.get? .PC = some (sitePC c.base 12) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 12 + sign_extend (m := 64) (-20#13) = sitePC c.base 7 := by
    change c.base + 48#64 + (-20#64) = c.base + 28#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 7) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 28 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg5 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 7) (.Regidx 5) false x y _ _ (-20#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch14 (e : Boundary c p s) (l : Live c p s t 14) {x : Address} (left : t.regs.get? .x16 = some x) {y : Address}
    (right : t.regs.get? .x7 = some y) :
    let m := prepared c.base 14 t
    (executeScalar (siteAt 14).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 7) else m) := by
  let m := prepared c.base 14 t
  have cur : m.regs.get? .PC = some (sitePC c.base 14) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 14 + sign_extend (m := 64) (-28#13) = sitePC c.base 7 := by
    change c.base + 56#64 + (-28#64) = c.base + 28#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 7) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 28 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg7 m _ ((prepare_read (by decide)).trans right)
  exact ShellSize.RISCV64.execute_bltu m _ _ _ _ _ (-28#13) _ cur lhs rhs dest aligned (e.profile _ prep).1

theorem branch17 (e : Boundary c p s) (l : Live c p s t 17) :
    let m := prepared c.base 17 t
    (executeScalar (siteAt 17).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 7)) := by
  let m := prepared c.base 17 t
  have cur : m.regs.get? .PC = some (sitePC c.base 17) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 17 + sign_extend (m := 64) (-40#21) = sitePC c.base 7 := by
    change c.base + 68#64 + (-40#64) = c.base + 28#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 7) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 28 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ (sequentialTarget c.base 17) (-40#21)
    cur (read_put _ _ _) (dest.symm ▸ aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

theorem branch19 (e : Boundary c p s) (l : Live c p s t 19) {x : Address} (left : t.regs.get? .x15 = some x) :
    let m := prepared c.base 19 t
    (executeScalar (siteAt 19).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then put m .nextPC (sitePC c.base 28) else m) := by
  let m := prepared c.base 19 t
  have cur : m.regs.get? .PC = some (sitePC c.base 19) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 19 + sign_extend (m := 64) (36#13) = sitePC c.base 28 := by
    change c.base + 76#64 + (36#64) = c.base + 112#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 28) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 112 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have ex := IdxFind.RISCV64.branch m (.Regidx 15) (.Regidx 0) true x 0#64 _ _ (36#13)
    cur lhs (by rfl) dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

end Libp2p.PeerEvict.RISCV64
