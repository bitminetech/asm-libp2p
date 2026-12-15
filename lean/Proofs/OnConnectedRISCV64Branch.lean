import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.OnConnectedRISCV64Recorded

noncomputable section
namespace Libp2p.OnConnected.RISCV64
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

variable {i j : Fin 45}

def redirect (b : Address) (i j : Fin 45) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 45) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 45) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 45) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch4 (e : Boundary c p s) (l : Live c p s t 4) {x : Address}
    (left : t.regs.get? .x15 = some x) {y : Address} (right : t.regs.get? .x16 = some y) :
    let m := prepared c.base 4 t
    (executeScalar (siteAt 4).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then m else put m .nextPC (sitePC c.base 43)) := by
  let m := prepared c.base 4 t
  have cur : m.regs.get? .PC = some (sitePC c.base 4) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 4 + sign_extend (m := 64) (156#13) = sitePC c.base 43 := by
    change c.base + 16#64 + (156#64) = c.base + 172#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 43) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 172 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg15 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg16 m _ ((prepare_read (by decide)).trans right)
  have ex := MuxRst.RISCV64.execute_bgeu m _ x y (.Regidx 15) (.Regidx 16) 156 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch15 (e : Boundary c p s) (l : Live c p s t 15) {x : Address} (left : t.regs.get? .x16 = some x) {y : Address}
    (right : t.regs.get? .x14 = some y) :
    let m := prepared c.base 15 t
    (executeScalar (siteAt 15).scalar).run m = .ok (.Retire_Success ())
      (if x = y then m else put m .nextPC (sitePC c.base 43)) := by
  let m := prepared c.base 15 t
  have cur : m.regs.get? .PC = some (sitePC c.base 15) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 15 + sign_extend (m := 64) (112#13) = sitePC c.base 43 := by
    change c.base + 60#64 + (112#64) = c.base + 172#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 43) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 172 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg16 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg14 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 16) (.Regidx 14) false x y _ _ (112#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch18 (e : Boundary c p s) (l : Live c p s t 18) {x : Address} (left : t.regs.get? .x14 = some x)  :
    let m := prepared c.base 18 t
    (executeScalar (siteAt 18).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then m else put m .nextPC (sitePC c.base 43)) := by
  let m := prepared c.base 18 t
  have cur : m.regs.get? .PC = some (sitePC c.base 18) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 18 + sign_extend (m := 64) (100#13) = sitePC c.base 43 := by
    change c.base + 72#64 + (100#64) = c.base + 172#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 43) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 172 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) false x 0#64 _ _ (100#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch21 (e : Boundary c p s) (l : Live c p s t 21) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x15 = some y) :
    let m := prepared c.base 21 t
    (executeScalar (siteAt 21).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 41) else m) := by
  let m := prepared c.base 21 t
  have cur : m.regs.get? .PC = some (sitePC c.base 21) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 21 + sign_extend (m := 64) (80#13) = sitePC c.base 41 := by
    change c.base + 84#64 + (80#64) = c.base + 164#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 41) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 164 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg15 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 14) (.Regidx 15) 80 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

theorem branch34 (e : Boundary c p s) (l : Live c p s t 34) {x : Address} (left : t.regs.get? .x12 = some x) {y : Address}
    (right : t.regs.get? .x13 = some y) :
    let m := prepared c.base 34 t
    (executeScalar (siteAt 34).scalar).run m = .ok (.Retire_Success ())
      (if x = y then put m .nextPC (sitePC c.base 43) else m) := by
  let m := prepared c.base 34 t
  have cur : m.regs.get? .PC = some (sitePC c.base 34) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 34 + sign_extend (m := 64) (36#13) = sitePC c.base 43 := by
    change c.base + 136#64 + (36#64) = c.base + 172#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 43) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 172 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg12 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg13 m _ ((prepare_read (by decide)).trans right)
  have ex := IdxFind.RISCV64.branch m (.Regidx 12) (.Regidx 13) true x y _ _ (36#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = y <;> simpa [test] using ex

theorem branch40 (e : Boundary c p s) (l : Live c p s t 40) :
    let m := prepared c.base 40 t
    (executeScalar (siteAt 40).scalar).run m = .ok (.Retire_Success ())
      (put m .nextPC (sitePC c.base 34)) := by
  let m := prepared c.base 40 t
  have cur : m.regs.get? .PC = some (sitePC c.base 40) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 40 + sign_extend (m := 64) (-24#21) = sitePC c.base 34 := by
    change c.base + 160#64 + (-24#64) = c.base + 136#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 34) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 136 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have ex := KeepOutbound.RISCV64.execute_unlinked_jump m _ (sequentialTarget c.base 40) (-24#21)
    cur (read_put _ _ _) (dest.symm ▸ aligned) (e.profile _ prep).1
  rw [dest] at ex
  exact ex

end Libp2p.OnConnected.RISCV64
