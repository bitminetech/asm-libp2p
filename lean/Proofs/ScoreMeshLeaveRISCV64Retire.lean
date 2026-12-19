import Proofs.ScoreMeshLeaveRISCV64Window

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

def Move (c : Call) (p : Mapping) (s t : Machine) (i j : Fin 159) (v : ScalarState) :=
  ∃ u, Recorded c (event c.base i) t u ∧ Live c p s u j ∧ Preserved t u ∧ RegisterView u v

theorem targetMatches (e : Boundary c p s) {n : Nat} (i : Fin 159) (imm : BitVec n)
    (ok : targetOk (siteAt i).offset imm = true) :
    sitePC c.base i + sign_extend (m := 64) imm =
      c.base + word (Int.ofNat (siteAt i).offset + imm.toInt).toNat ∧
    Sail.BitVec.access (sitePC c.base i + sign_extend (m := 64) imm) 0 = 0#1 := by
  simp only [targetOk,Bool.and_eq_true,beq_iff_eq] at ok
  change c.base + word (siteAt i).offset + _ = _ ∧
    Sail.BitVec.access (c.base + word (siteAt i).offset + sign_extend (m := 64) imm) 0 = _
  rw [BitVec.add_assoc,ok.1]
  exact ⟨rfl,VarintLength.RISCV64.aligned_offset _ e.even _ ok.2⟩

theorem fallEq (h : (siteAt i).offset + (siteAt i).encoding.width = j.val*4) :
    sequentialTarget 0 i = sitePC 0 j := by
  unfold sequentialTarget sitePC
  rw [address_offset,h,layout j]

theorem arithLink {v : ScalarState} {op : instruction} {dst : regidx} {w : Word}
    (opKind : ArithmeticEffect v op dst w) (m : Machine) (view : RegisterView m v) :
    (executeScalar op).run m = .ok (.Retire_Success ()) (replaceReg m w dst) ∧
    (∀ site : Site, site.scalar = op → ∀ b, observe b site m = ⟨b + word site.offset,
      granulesAt (b + word site.offset) site.encoding,none⟩) := by
  constructor
  · have same : executeScalar op = BehaviourPenalty.RISCV64.executeBase op := by cases opKind <;> rfl
    rw [same]
    exact opKind.execute m view
  · intro site ha b
    unfold observe
    rw [ha]
    cases opKind <;> rfl

theorem arithmeticMove (e : Boundary c p s) (l : Live c p s t i) {v : ScalarState}
    (view : RegisterView t v) {dst : regidx} {w : Word}
    (op : ArithmeticEffect v (siteAt i).scalar dst w) (ok : scratch dst = true)
    (seq : (siteAt i).offset + (siteAt i).encoding.width = j.val * 4) :
    Move c p s t i j (v.write dst w) := by
  let prep := prepared c.base i t
  have setup : RegisterView prep v := view.set_next_pc _
  have result := arithLink op prep setup
  have next : (replaceReg prep w dst).regs.get? .nextPC = some (sequentialTarget c.base i) :=
    (read_replace_next_pc _ _ _).trans (read_put _ _ _)
  have edge : Edge c i t (put (replaceReg prep w dst) .PC (sequentialTarget c.base i)) := l.step e result.1 next
  obtain ⟨safe,frame⟩ := replaceSafe (l.stable.put .nextPC (sequentialTarget c.base i) rfl) dst w ok
  have intact := ((Preserved.next t _).trans frame).trans (Preserved.pc _ (sequentialTarget c.base i))
  refine ⟨_,edge.recorded ((arithLink op t view).2 _ rfl c.base),
    ⟨safe.put .PC _ rfl,?_,(read_put _ _ _).trans (congrArg some (pc_next _ _ _ (fallEq seq)))⟩,
    intact,(setup.write _ _).set_pc _⟩
  unfold Placement.view prep prepared
  rw [intact.mem]
  exact l.loaded

end Libp2p.ScoreMeshLeave.RISCV64
