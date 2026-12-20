import Proofs.BehaviourPenaltyRISCV64Scalar
import Proofs.PeerScoreRISCV64Progress

noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 put28)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}




variable {i j : Fin 166}

theorem stepBranch (e : Boundary c p s) (l : Live c p s t i) {k : Fin 166}
    (imm : BitVec 13) (a b : regidx) (op : bop) (x y : Word)
    (kind : (siteAt i).scalar = .BTYPE (imm,b,a,op))
    (addr : word (siteAt i).offset + sign_extend (m := 64) imm = word (siteAt j).offset)
    (seq : sequentialTarget 0 i = sitePC 0 k)
    (lhs : (rX_bits a).run (prepared c.base i t) = .ok x (prepared c.base i t))
    (rhs : (rX_bits b).run (prepared c.base i t) = .ok y (prepared c.base i t)) :
    (∀ f, (executeScalar (siteAt i).scalar f).run (prepared c.base i t) =
      .ok (.Retire_Success (),f) (if BehaviourPenalty.RISCV64.branchTaken op x y then
        put (prepared c.base i t) .nextPC (sitePC c.base j) else prepared c.base i t)) ∧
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
  exact ⟨fun f => integer_run f _ run,seq⟩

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
  exact l.taken e (by intro f; rw [kind];exact integer_run f _ run)


theorem branchSegment (e : Boundary c p s) (l : Live c p s t i) (f : Binary64.File)
    {k : Fin 166} (imm : BitVec 13) (a b : regidx) (op : bop) (x y : Word)
    (kind : (siteAt i).scalar = .BTYPE (imm,b,a,op))
    (addr : word (siteAt i).offset + sign_extend (m := 64) imm = word (siteAt j).offset)
    (seq : sequentialTarget 0 i = sitePC 0 k)
    (lhs : (rX_bits a).run (prepared c.base i t) = .ok x (prepared c.base i t))
    (rhs : (rX_bits b).run (prepared c.base i t) = .ok y (prepared c.base i t))
    (obs : observe c.base (siteAt i) t = event c.base i) :
    Step c p s t f i (if BehaviourPenalty.RISCV64.branchTaken op x y then j else k) none f := by
  have run := (stepBranch e l imm a b op x y kind addr seq lhs rhs).1
  split
  next h =>
    simp only [h,if_true] at run
    obtain ⟨edge,live⟩ := l.taken e run
    exact stepOf (edge f) live ⟨rfl,fun r hr => redirected _ _ _ _ r hr.1 hr.2.1⟩ obs
  next h =>
    simp only [h,if_false] at run
    obtain ⟨edge,live⟩ := l.fall e seq run
    exact stepOf (edge f) live ⟨rfl,fun r hr => proceeded _ _ _ r hr.1 hr.2.1⟩ obs

end Libp2p.PeerScore.RISCV64
