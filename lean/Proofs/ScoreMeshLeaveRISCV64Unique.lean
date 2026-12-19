import Proofs.ScoreMeshLeaveRISCV64Prepare

noncomputable section
namespace Libp2p.ScoreMeshLeave.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

variable {c : Call} {p : Mapping} {s t u : Machine} {i j : Fin 159}

theorem locate {a : Site} (inText : a ∈ sites) : ∃ i : Fin 159, a = siteAt i := by
  obtain ⟨i,h,rfl⟩ := List.mem_iff_getElem.mp inText
  exact ⟨⟨i,h⟩,rfl⟩

theorem cancelAdd {a b d : Word} (h : a + b = a + d) : b = d := by bv_omega

theorem distinct {a b : Site} (ha : a ∈ sites) (hb : b ∈ sites) (base : Word)
    (eq : some (base + word a.offset) = some (base + word b.offset)) : a = b := by
  obtain ⟨i,rfl⟩ := locate ha
  obtain ⟨j,rfl⟩ := locate hb
  rw [layout,layout] at eq
  have hx := cancelAdd (Option.some.inj eq)
  have n := congrArg BitVec.toNat hx
  simp only [word,BitVec.toNat_ofNat] at n
  exact congrArg siteAt (Fin.ext (by omega))

def Halt (c : Call) (t : Machine) := t.regs.get? .PC = some c.caller ∨ t.regs.get? .PC = some c.child.base

theorem leftText (e : Boundary c p s) (halt : Halt c t) (a : Site) (ha : a ∈ sites)
    (here : t.regs.get? .PC = some (c.base + word a.offset)) : False := by
  rcases halt with stop|enter
  · exact e.returnOutside _ ha (Option.some.inj (here.symm.trans stop))
  · have small := (site_bounds ha).1
    have wrong : c.base + word a.offset = c.base - 11312 := Option.some.inj (here.symm.trans enter)
    rw [BitVec.sub_eq_add_neg] at wrong
    have off := congrArg BitVec.toNat (cancelAdd wrong)
    change a.offset % 2^64 = 18446744073709540304 at off
    unfold executableExtent at small
    omega

theorem sameExecution (e : Boundary c p s) {a b d : Machine} {xs ys : Events}
    (one : Segment c.base c.caller a xs b) (two : Segment c.base c.caller a ys d)
    (last : Halt c b) (other : Halt c d) : xs = ys ∧ b = d := by
  induction one generalizing d ys with
  | done =>
    cases two with
    | done => exact ⟨rfl,rfl⟩
    | next site _ inside pc => exact False.elim (leftText e last site inside pc)
  | next site _ inside pc _ _ retire _ ih =>
    cases two with
    | done => exact False.elim (leftText e other site inside pc)
    | next alt _ altIn pc' _ _ retire' tail =>
      cases distinct inside altIn _ (pc.symm.trans pc')
      cases (EStateM.Result.ok.inj (retire.symm.trans retire')).2
      obtain ⟨rfl,rfl⟩ := ih tail last other
      exact ⟨rfl,rfl⟩

theorem distinctStops (e : Boundary c p s) : c.child.base ≠ c.caller := by
  have h := e.childOutside Decay.RISCV64.sites[0] (List.getElem_mem (by decide))
  change c.child.base + 0#64 ≠ _ at h
  rwa [BitVec.add_zero] at h

inductive Checked (c : Call) (p : Mapping) (s : Machine) : Events → ChildEvents → Events → Machine → Prop
  | direct {xs t} (steps : Segment c.base c.caller s xs t) (back : t.regs.get? .PC = some c.caller) :
      Checked c p s xs [] [] t
  | square {xs ys t u v} (first : Segment c.base c.caller s xs t)
      (entry : Decay.RISCV64.Entry c.child p t)
      (call : Decay.RISCV64.Run c.child p t u)
      (last : Segment c.base c.caller u ys v) (back : v.regs.get? .PC = some c.caller) :
      Checked c p s xs (Decay.RISCV64.callTrace c.child p t) ys v

variable {x z l m : Events} {y r : ChildEvents}

theorem Checked.run (a : Checked c p s x y z t) : Run c p s x y z t := by
  cases a with
  | direct step pc => exact .direct step pc
  | square step entry callee last back => exact .square step entry.pc callee last back

theorem Checked.unique (e : Boundary c p s) (a : Checked c p s x y z t)
    (b : Run c p s l r m u) : l = x ∧ r = y ∧ m = z ∧ u = t := by
  cases a with
  | direct seg pc =>
    cases b with
    | direct other back =>
      obtain ⟨rfl,rfl⟩ := sameExecution e seg other (.inl pc) (.inl back)
      exact ⟨rfl,rfl,rfl,rfl⟩
    | square step entry _ _ _ =>
      cases (sameExecution e seg step (.inl pc) (.inr entry)).2
      exact False.elim (distinctStops e (Option.some.inj (entry.symm.trans pc)))
  | square step entry callee last back =>
    cases b with
    | direct other pc =>
      cases (sameExecution e step other (.inr entry.pc) (.inl pc)).2
      exact False.elim (distinctStops e (Option.some.inj (entry.pc.symm.trans pc)))
    | square first here call tail done =>
      obtain ⟨rfl,rfl⟩ := sameExecution e step first (.inr entry.pc) (.inr here)
      obtain ⟨_,_,_,det,_⟩ := Decay.RISCV64.equal.termination _ _ _ entry
      cases (det _ callee).trans (det _ call).symm
      obtain ⟨rfl,rfl⟩ := sameExecution e last tail (.inl back) (.inl done)
      exact ⟨rfl,rfl,rfl,rfl⟩

end Libp2p.ScoreMeshLeave.RISCV64
