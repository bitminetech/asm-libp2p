import Proofs.ScoreMeshLeaveRISCV64Retire

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open BehaviourPenalty.RISCV64 (ScalarState RegisterView physicalReg projectReg
  ArithmeticEffect scalarStep branchTaken replaceReg read_replace_next_pc
  execute_branch execute_unlinked_jump)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

theorem branchMove (e : Boundary c p s) (l : Live c p s t i) {v : ScalarState}
    (view : RegisterView t v) {imm : BitVec 13} {a b : regidx} {op : bop}
    (shape : (siteAt i).scalar = .BTYPE (imm,a,b,op))
    (ok : targetOk (siteAt i).offset imm = true)
    (dest : (if branchTaken op (v.read b) (v.read a)
      then (Int.ofNat (siteAt i).offset + imm.toInt).toNat
      else (siteAt i).offset + (siteAt i).encoding.width) = j.val*4) :
    Move c p s t i j v := by
  have pc : (prepared c.base i t).regs.get? .PC = some (sitePC c.base i) :=
    (prepare_read (by decide : Register.PC ≠ .nextPC)).trans l.pc
  have setup := view.set_next_pc (sequentialTarget c.base i)
  have ht := targetMatches e i imm ok
  have run := execute_branch _ b a op _ _ _ imm pc (setup.read b) (setup.read a) ht.2
    (e.profile _ (l.stable.put .nextPC _ rfl)).1
  have obs : observe c.base (siteAt i) t = event c.base i := by unfold observe;rw [shape];rfl
  by_cases take : branchTaken op (v.read b) (v.read a) = true
  · rw [if_pos take] at dest
    rw [if_pos take, ht.1, dest, ← layout j] at run
    obtain ⟨edge,live⟩ := l.taken (j := j) e (by rw [shape];exact run)
    exact ⟨_,edge.recorded obs,live,((Preserved.next _ _).trans (Preserved.next _ _)).trans
      (Preserved.pc _ _),(setup.set_next_pc _).set_pc _⟩
  · rw [if_neg take] at dest run
    obtain ⟨edge,live⟩ := l.fall e (fallEq dest) (by rw [shape];exact run)
    exact ⟨_,edge.recorded obs,live,(Preserved.next _ _).trans (Preserved.pc _ _),setup.set_pc _⟩

theorem jumpMove (e : Boundary c p s) (l : Live c p s t i) {v : ScalarState}
    (view : RegisterView t v) {imm : BitVec 21}
    (shape : (siteAt i).scalar = .JAL (imm,zreg)) (ok : targetOk (siteAt i).offset imm = true)
    (dest : (Int.ofNat (siteAt i).offset + imm.toInt).toNat = j.val * 4) :
    Move c p s t i j v := by
  have pc : (prepared c.base i t).regs.get? .PC = some (sitePC c.base i) :=
    (prepare_read (by decide : Register.PC ≠ .nextPC)).trans l.pc
  have ht := targetMatches e i imm ok
  have run := execute_unlinked_jump _ _ (sequentialTarget c.base i) imm pc (read_put _ _ _) ht.2
    (e.profile _ (l.stable.put .nextPC _ rfl)).1
  rw [ht.1, dest, ← layout j] at run
  obtain ⟨edge,live⟩ := l.taken (j := j) e (by rw [shape];exact run)
  have obs : observe c.base (siteAt i) t = event c.base i := by unfold observe;rw [shape];rfl
  exact ⟨_,edge.recorded obs,live,((Preserved.next _ _).trans (Preserved.next _ _)).trans
    (Preserved.pc _ _),((view.set_next_pc _).set_next_pc _).set_pc _⟩

theorem move (e : Boundary c p s) (l : Live c p s t i) {v w : ScalarState}
    (view : RegisterView t v) (inside : 40 ≤ i.val ∧ i.val < 137)
    (step : scalarStep (siteAt i) v = some (.offset (j.val * 4),w)) :
    Move c p s t i j w := by
  rcases classify _ _ (accepted i inside) v with
    ⟨dst,value,kind,ok⟩|⟨imm,a,b,k,shape,ok⟩|⟨imm,shape,ok⟩
  · rw [kind.scalar] at step
    obtain ⟨seq,rfl⟩ := Prod.mk.inj (Option.some.inj step)
    exact arithmeticMove e l view kind ok (BehaviourPenalty.RISCV64.StepTarget.offset.inj seq)
  · unfold scalarStep at step
    rw [shape] at step
    obtain ⟨seq,rfl⟩ := Prod.mk.inj (Option.some.inj step)
    exact branchMove e l view shape ok (BehaviourPenalty.RISCV64.StepTarget.offset.inj seq)
  · unfold scalarStep at step
    rw [shape] at step
    obtain ⟨seq,rfl⟩ := Prod.mk.inj (Option.some.inj step)
    exact jumpMove e l view shape ok (BehaviourPenalty.RISCV64.StepTarget.offset.inj seq)

end Libp2p.ScoreMeshLeave.RISCV64
