import Proofs.ScoreMeshLeaveRISCV64Moves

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

def visits (c : Call) (path : List Nat) :=
  path.map fun index => event c.base (Fin.ofNat 159 index)

theorem Sum.Walk.bounded {i k : Nat} {v w : ScalarState} {path : List Nat}
    (h : Sum.Walk i k v path w) (endOK : k < 159) : i < 159 := by
  cases h with
  | done => exact endOK
  | step idx _ _ _ => exact idx

theorem Sum.Walk.run {a b : Nat} {v w : ScalarState} {path : List Nat}
    (h : Sum.Walk a b v path w) (e : Boundary c p s)
    (first : a < 159) (last : b < 159)
    (l : Live c p s t ⟨a,first⟩) (view : RegisterView t v) :
    ∃ u, Segment c.base c.caller t (visits c path) u ∧ Live c p s u ⟨b,last⟩ ∧
      Preserved t u ∧ RegisterView u w := by
  induction h generalizing t with
  | done => exact ⟨_,.done _,l,Preserved.refl _,view⟩
  | @step i j k v z w tail idx inside act rest ih =>
    have hj := rest.bounded last
    obtain ⟨m,edge,next,frame,newView⟩ := move (j := ⟨j,hj⟩) e l view inside act
    obtain ⟨out,trace,result,kept,finalView⟩ := ih hj last next newView
    have eq : Fin.ofNat 159 i = ⟨i,idx⟩ := Fin.ext (Nat.mod_eq_of_lt idx)
    refine ⟨out,?_,result,frame.trans kept,finalView⟩
    simp only [visits,List.map_cons,eq]
    exact edge trace

def snapshot (t : Machine) : ScalarState :=
  ⟨fun r => (projectReg t r).getD 0,fun _ => 0,none,0⟩

theorem snapshotView (h : ScoreInvalid.RISCV64.Initialized t) : RegisterView t (snapshot t) := by
  rintro ⟨k⟩
  by_cases z : k = 0#5
  · subst k; rfl
  have nz : (regidx.Regidx k == zreg) = false := by
    change (k == 0#5) = false
    exact beq_eq_false_iff_ne.mpr z
  obtain ⟨v,stored⟩ := h k
  simp only [ScalarState.read,nz,Bool.false_eq_true,if_false,snapshot,projectReg,if_neg z]
  have filled {α : Type} (x : Option α) (f : α → Word) (v : α) (eq : x = some v) :
      x.map f = some ((x.map f).getD 0) := by rw [eq]; rfl
  exact filled _ _ v stored

theorem project12 (m : Machine) : projectReg m (.Regidx 12) = m.regs.get? .x12 := by
  change (m.regs.get? .x12).map (fun v => v) = m.regs.get? .x12
  cases m.regs.get? .x12 <;> rfl

theorem project13 (m : Machine) : projectReg m (.Regidx 13) = m.regs.get? .x13 := by
  change (m.regs.get? .x13).map (fun v => v) = m.regs.get? .x13
  cases m.regs.get? .x13 <;> rfl

theorem project14 (m : Machine) : projectReg m (.Regidx 14) = m.regs.get? .x14 := by
  change (m.regs.get? .x14).map (fun v => v) = m.regs.get? .x14
  cases m.regs.get? .x14 <;> rfl


theorem executeSum (x y : Word) :
    ∃ path : List Nat, path.length ≤ 395 ∧
      ∀ {c p s t}, Boundary c p s → Live c p s t 40 →
        t.regs.get? .x13 = some x → t.regs.get? .x14 = some y →
        ∃ u, Segment c.base c.caller t (visits c path) u ∧ Live c p s u 137 ∧
          Preserved t u ∧ u.regs.get? .x13 = some (Binary64.rvAdd x y).1 ∧
          u.regs.get? .x12 = some (Sum.flagWord (Binary64.rvAdd x y).2) := by
  obtain ⟨path,lim,flow⟩ := Sum.add x y
  refine ⟨path,lim,?_⟩
  intro c p s t e l a b
  have view := snapshotView (l.stable.initialized e.gprs)
  have xreg : projectReg t (.Regidx 13) = some x := (project13 _).trans a
  have yreg : projectReg t (.Regidx 14) = some y := (project14 _).trans b
  obtain ⟨w,walk,result⟩ := flow _ ⟨Option.some.inj ((view _).symm.trans xreg),
    Option.some.inj ((view _).symm.trans yreg)⟩
  obtain ⟨u,trace,live,frame,out⟩ := walk.run e (by decide) (by decide) l view
  refine ⟨u,trace,live,frame,?_,?_⟩
  · exact (project13 _).symm.trans ((out (.Regidx 13)).trans (congrArg some result.1))
  · exact (project12 _).symm.trans ((out (.Regidx 12)).trans (congrArg some result.2))

end Libp2p.ScoreMeshLeave.RISCV64
