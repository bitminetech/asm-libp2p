import Models.CheckEventRoute
import Proofs.CheckEventArithmetic

namespace Libp2p.CheckEvent

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

variable {q : Input} {a b c : Gate} {xs ys : List Gate} {m n : Nat} {v : Verdict}

theorem Walk.append (h : Walk q a xs b) (k : Walk q b ys c) : Walk q a (xs ++ ys) c := by
  induction h with
  | done => exact k
  | more step _ ih => exact .more step (ih k)

theorem halt (q : Input) (v : Verdict) : ¬enabled q (finish v) := by
  cases v <;> exact id

theorem Walk.unique (h : Walk q a xs b) (last : ¬enabled q b) (k : Walk q a ys b) : xs = ys := by
  induction h generalizing ys with
  | done =>
    cases k with
    | done => rfl
    | more f _ => exact False.elim (last f.safe)
  | more step _ ih =>
    cases k with
    | done => exact False.elim (last step.safe)
    | more f tail =>
      cases step.next.symm.trans f.next
      exact congrArg _ (ih last tail)

def Reach (q : Input) (a b : Gate) (limit : Nat) :=
  ∃ xs, Walk q a xs b ∧ xs.length ≤ limit

theorem Reach.refl (q : Input) (a : Gate) (m : Nat) : Reach q a a m :=
  ⟨[], .done _, Nat.zero_le _⟩

theorem Reach.chain (h : Reach q a b m) (k : Reach q b c n) : Reach q a c (m+n) := by
  obtain ⟨xs,x,hx⟩ := h
  obtain ⟨ys,y,hy⟩ := k
  exact ⟨_,x.append y,by rw [List.length_append]; omega⟩

theorem Reach.raise (h : Reach q a b m) (le : m ≤ n) : Reach q a b n := by
  obtain ⟨xs,w,hx⟩ := h
  exact ⟨_,w, Nat.le_trans hx le⟩

theorem Edge.pre (e : Edge q a b) (h : Reach q b c n) : Reach q a c (n+1) := by
  obtain ⟨xs,w,hx⟩ := h
  exact ⟨_,.more e w, Nat.succ_le_succ hx⟩

theorem Edge.single (e : Edge q a b) : Reach q a b 1 := e.pre (.refl _ _ 0)

def Done (q : Input) (a : Gate) (v : Verdict) (n : Nat) :=
  Reach q a (finish v) n ∧ (v = .checkAddress → 56 ≤ q.extent.toNat)

theorem Edge.lead (e : Edge q a b) (h : Done q b v n) : Done q a v (n+1) :=
  ⟨e.pre h.1, h.2⟩

theorem Done.raise (h : Done q a v n) (le : n ≤ m) : Done q a v m := ⟨h.1.raise le, h.2⟩

theorem rejected (q : Input) (m : Nat) : Done q .bad .reject m :=
  ⟨.refl _ _ _,by intro w; cases w⟩

theorem accepted (q : Input) (m : Nat) : Done q .ok .accept m :=
  ⟨.refl _ _ _,by intro w; cases w⟩

theorem addressed (q : Input) (m : Nat) (h : 56 ≤ q.extent.toNat) :
    Done q .address .checkAddress m := ⟨.refl _ _ _,fun _ => h⟩


end Libp2p.CheckEvent
