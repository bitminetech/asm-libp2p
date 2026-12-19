import Proofs.ScoreMeshLeaveRISCV64Walk
import Proofs.ScoreMeshLeaveRISCV64CSR
import Proofs.ScoreMeshLeaveRISCV64Child

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

structure At (c : Call) (p : Mapping) (s t : Machine) (i : Fin 159) (m : Machine) (f : Controls) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  mem : t.mem = m.mem
  ctl : controls t = f

def saved (c : Call) (p : Mapping) (s : Machine) := storeWord p s (c.frame+40) c.caller
def savedCell (c : Call) (p : Mapping) (s : Machine) :=
  storeWord p (saved c p s) (c.frame+24) c.cell
def args (c : Call) (p : Mapping) (s : Machine) (d : Word) :=
  storeWord p (storeWord p (storeWord p (savedCell c p s) c.frame d) (c.frame+8) d) (c.frame+16) 0
def squared (c : Call) (p : Mapping) (s : Machine) (d : Word) :=
  storeWord p (args c p s d) c.frame (product d)

theorem afterSave (e : Boundary c p s) (a : Word) (field : c.field a) :
    loadWord p (saved c p s) a = loadWord p s a :=
  away e (.inl (.inr (.inr (.inr (.inr rfl))))) ⟨rfl,.inl field⟩
    (by intro eq;subst a;exact e.frameAway _ (.inr (.inr (.inr (.inr rfl)))) field) _

theorem reg31 (m : Machine) (v : Word) (read : m.regs.get? .x31 = some v) :
    (rX_bits (.Regidx 31)).run m = .ok v m := by
  apply BehaviourPenalty.RISCV64.read_a_gpr
  change (m.regs.get? .x31).map (fun a => a) = _
  rw [read]; rfl

theorem put31 (m : Machine) (v : Word) :
    (wX_bits (.Regidx 31) v).run m = .ok () (put m .x31 v) :=
  BehaviourPenalty.RISCV64.write_a_gpr _ _ _

theorem stepBranch (e : Boundary c p s) (l : Live c p s t i) {k : Fin 159}
    (imm : BitVec 13) (a b : regidx) (op : bop) (x y : Word)
    (kind : (siteAt i).scalar = .BTYPE (imm,b,a,op))
    (addr : word (siteAt i).offset + sign_extend (m := 64) imm = word (siteAt j).offset)
    (seq : sequentialTarget 0 i = sitePC 0 k)
    (lhs : (rX_bits a).run (prepared c.base i t) = .ok x (prepared c.base i t))
    (rhs : (rX_bits b).run (prepared c.base i t) = .ok y (prepared c.base i t)) :
    (executeScalar (siteAt i).scalar).run (prepared c.base i t) =
      .ok (.Retire_Success ()) (if BehaviourPenalty.RISCV64.branchTaken op x y then
        put (prepared c.base i t) .nextPC (sitePC c.base j) else prepared c.base i t) ∧
    sequentialTarget 0 i = sitePC 0 k := by
  have pc : (prepared c.base i t).regs.get? .PC = some (sitePC c.base i) :=
    (prepare_read (by decide : Register.PC ≠ .nextPC)).trans l.pc
  have dest : sitePC c.base i + sign_extend (m := 64) imm = sitePC c.base j := by
    unfold sitePC
    rw [BitVec.add_assoc,addr]
  have even : Sail.BitVec.access (sitePC c.base i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [dest]
    exact VarintLength.RISCV64.aligned_offset _ e.even _ (site_bounds (siteAt_mem j)).2.1
  have run := BehaviourPenalty.RISCV64.execute_branch _ _ _ op _ _ _ imm pc lhs rhs even
    (e.profile _ (l.stable.put .nextPC _ rfl)).1
  rw [dest] at run
  rw [kind]
  exact ⟨run,seq⟩

theorem stepJump (e : Boundary c p s) (l : Live c p s t i) (imm : BitVec 21)
    (kind : (siteAt i).scalar = .JAL (imm,zreg))
    (addr : word (siteAt i).offset + sign_extend (m := 64) imm = word (siteAt j).offset) :
    Edge c i t (redirect c.base i j t) ∧ Live c p s (redirect c.base i j t) j := by
  have pc : (prepared c.base i t).regs.get? .PC = some (sitePC c.base i) :=
    (prepare_read (by decide : Register.PC ≠ .nextPC)).trans l.pc
  have dest : sitePC c.base i + sign_extend (m := 64) imm = sitePC c.base j := by
    unfold sitePC
    rw [BitVec.add_assoc,addr]
  have even : Sail.BitVec.access (sitePC c.base i + sign_extend (m := 64) imm) 0 = 0#1 := by
    rw [dest]
    exact VarintLength.RISCV64.aligned_offset _ e.even _ (site_bounds (siteAt_mem j)).2.1
  have run := BehaviourPenalty.RISCV64.execute_unlinked_jump _ _ (sequentialTarget c.base i) imm pc
    (read_put _ _ _) even (e.profile _ (l.stable.put .nextPC _ rfl)).1
  rw [dest] at run
  exact l.taken e (by rw [kind];exact run)

end Libp2p.ScoreMeshLeave.RISCV64
