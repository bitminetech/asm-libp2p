import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.StreamProposeRISCV64Calls

noncomputable section
namespace Libp2p.StreamPropose.RISCV64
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

variable {i j : Fin 29}

def redirect (b : Address) (i j : Fin 29) (t : Machine) :=
  put (put (prepared b i t) .nextPC (sitePC b j)) .PC (sitePC b j)

def proceed (b : Address) (i : Fin 29) (t : Machine) :=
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

theorem redirected (b : Address) (i j : Fin 29) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (redirect b i j t).regs.get? reg = t.regs.get? reg := by
  rw [redirect,read_put_other _ _ _ _ pc,read_put_other _ _ _ _ next]
  exact prepare_read next

theorem proceeded (b : Address) (i : Fin 29) (t : Machine) (reg : Register)
    (pc : reg ≠ .PC) (next : reg ≠ .nextPC) :
    (proceed b i t).regs.get? reg = t.regs.get? reg := by
  rw [proceed,read_put_other _ _ _ _ pc]
  exact prepare_read next

theorem branch7 (e : Boundary c p s) (l : Live c p s t 7) {x : Address} (left : t.regs.get? .x7 = some x)  :
    let m := prepared c.base 7 t
    (executeScalar (siteAt 7).scalar).run m = .ok (.Retire_Success ())
      (if x ≠ 0#64 then put m .nextPC (sitePC c.base 19) else m) := by
  let m := prepared c.base 7 t
  have cur : m.regs.get? .PC = some (sitePC c.base 7) := (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 7 + sign_extend (m := 64) (48#13) = sitePC c.base 19 := by
    change c.base + 28#64 + (48#64) = c.base + 76#64
    rw [BitVec.add_assoc]; rfl
  have aligned : Sail.BitVec.access (sitePC c.base 19) 0 = 0#1 :=
    VarintLength.RISCV64.aligned_offset _ e.even 76 (by decide)
  have prep : Stable p s m := l.stable.put .nextPC _ rfl
  have lhs := reg7 m _ ((prepare_read (by decide)).trans left)
  have rhs : (rX_bits (.Regidx 0)).run m = .ok 0#64 m := rfl
  have ex := IdxFind.RISCV64.branch m (.Regidx 7) (.Regidx 0) false x 0#64 _ _ (48#13)
    cur lhs rhs dest aligned (e.profile _ prep).1
  by_cases test : x = 0#64 <;> simpa [test] using ex

private theorem execute_jump (s : Machine) (pc next target : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some next)
    (destination : pc + (32) = target) (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL (32) (.Regidx 0)).run s = .ok (.Retire_Success ()) (put s .nextPC target) := by
  have nr : (get_next_pc ()).run s = .ok next s := run_read s .nextPC next atNext
  have zr (m : Machine) : (wX_bits (.Regidx 0) next).run m = .ok () m := rfl
  have sign : sign_extend (m := 64) (32 : BitVec 21) = 32 := rfl
  simp only [execute_JAL, run_bind, run_pure, nr, run_read s .PC pc atPC, sign,
    destination, Discv5.RISCV64.LinuxRAM.permit_jump s _ aligned compressed, zr]


theorem jump18 (e : Boundary c p s) (l : Live c p s t 18) :
    (executeScalar (siteAt 18).scalar).run (prepared c.base 18 t) = .ok (.Retire_Success ())
      (put (prepared c.base 18 t) .nextPC (sitePC c.base 26)) := by
  have cur : (prepared c.base 18 t).regs.get? .PC = some (sitePC c.base 18) :=
    (prepare_read (by decide)).trans l.pc
  have dest : sitePC c.base 18 + (32) = sitePC c.base 26 := by
    change c.base + 72#64 + (32#64) = c.base + 104#64
    rw [BitVec.add_assoc];rfl
  exact execute_jump _ _ _ _ cur (read_put _ _ _) dest
    (VarintLength.RISCV64.aligned_offset _ e.even 104 (by decide))
    (e.profile _ (l.stable.put .nextPC _ rfl)).1
end Libp2p.StreamPropose.RISCV64
