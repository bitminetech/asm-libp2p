import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.ConnSendCloseRISCV64Recorded

noncomputable section
namespace Libp2p.ConnSendClose.RISCV64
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



variable {i j : Fin 24}

def redirect (b : Address) (i j : Fin 24) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 24) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 24) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 24) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next


theorem branch2 (e : Boundary c p s) (l : Live c p s t 2) {x : Address}
    (left : t.regs.get? .x14 = some x) :
    let m := prepared c.base 2 t
    (executeScalar (siteAt 2).scalar).run m = .ok (.Retire_Success ())
      (if x = 0#64 then m else put m .nextPC (sitePC c.base 20)) := by
  let m := prepared c.base 2 t
  have cur : m.regs.get? .PC = some (sitePC c.base 2) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 2 + sign_extend (m := 64) (46#13) = sitePC c.base 20 := by
    change c.base + 6#64 + (46#64) = c.base + 52#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 20) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 52 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 14) (.Regidx 0) false x 0#64 _ _ (46#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

theorem branch9 (e : Boundary c p s) (l : Live c p s t 9) {x : Address}
    (left : t.regs.get? .x14 = some x) {y : Address} (right : t.regs.get? .x17 = some y) :
    let m := prepared c.base 9 t
    (executeScalar (siteAt 9).scalar).run m = .ok (.Retire_Success ())
      (if x.toNat < y.toNat then put m .nextPC (sitePC c.base 20) else m) := by
  let m := prepared c.base 9 t
  have cur : m.regs.get? .PC = some (sitePC c.base 9) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 9 + sign_extend (m := 64) (30#13) = sitePC c.base 20 := by
    change c.base + 22#64 + (30#64) = c.base + 52#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 20) 0 = 0#1 := VarintLength.RISCV64.aligned_offset _ e.even 52 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg14 m _ ((prepare_read (by decide)).trans left)
  have rhs := reg17 m _ ((prepare_read (by decide)).trans right)
  have ex := ShellSize.RISCV64.execute_bltu m _ x y (.Regidx 14) (.Regidx 17) 30 _
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x.toNat < y.toNat <;> simpa [test] using ex

private theorem execute_jump (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + 6 = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL 6 (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (6 : BitVec 21) = 6 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump19 (e : Boundary c p s) (l : Live c p s t 19) :
    (executeScalar (siteAt 19).scalar).run (prepared c.base 19 t) = .ok (.Retire_Success ())
      (put (prepared c.base 19 t) .nextPC (sitePC c.base 21)) := by
  have cur : (prepared c.base 19 t).regs.get? .PC = some (sitePC c.base 19) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 19 + 6 = sitePC c.base 21 := by
    change c.base + 50#64 + 6#64 = c.base + 56#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 56 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1

end Libp2p.ConnSendClose.RISCV64
