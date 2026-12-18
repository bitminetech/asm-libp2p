import Proofs.RandomBelowGeometry

namespace Libp2p.RandomBelow
open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
variable {q : Layout} {m t u : Memory}

theorem laneAfter (m : Memory) (p v : Word) (i j : Nat) (lt : i < j) (fit : j < 16) :
    (m.write64 (p + word (8*i)) v).read64 (p + word (8*j)) = m.read64 (p + word (8*j)) := by
  apply RandomBlock.cell64
  intro k
  apply write64_cells_outside
  rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_comm p,BitVec.sub_eq_add_neg,BitVec.neg_add,BitVec.sub_eq_add_neg,
    ← BitVec.add_assoc,BitVec.add_assoc _ p,← BitVec.sub_eq_add_neg p p,BitVec.sub_self,
    BitVec.add_zero,← BitVec.sub_eq_add_neg,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*j+k.val < 2^64 by omega),Nat.mod_eq_of_lt (show 8*i < 2^64 by omega)]
  omega

structure Returned (q : Layout) (m t u : Memory) : Prop where
  ready : Prepared q m t
  frame : RandomBlock.Frame q.child t.read8 u.read8
  correct : RandomBlock.Agreement q.child t u

structure AccessAfter (q : Layout) (m t u : Memory) extends Returned q m t u where
  cells : ∀ p, ¬q.child.state.Contains p → ¬q.child.owned.Contains p → ¬q.child.counter.Contains p →
    u.cells p = t.cells p
  read : ∀ a n, t.canRead a n = true → u.canRead a n = true

theorem Layout.Valid.outside (_g : q.Valid) (room : 32 ≤ q.size)
    (a : Word) (away : ¬q.localArea.Contains a) : ¬q.child.state.Contains a := by
  intro hit
  apply away
  change q.pack.toNat ≤ a.toNat ∧ a.toNat < q.pack.toNat + q.size
  exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left room _)⟩

theorem Returned.frameAll (h : Returned q m t u) (g : q.Valid) (room : 32 ≤ q.size) :
    Frame q m.read8 u.read8 := by
  intro p l stack cnt _
  refine (h.frame p (g.outside room p l) stack cnt).trans ?_
  unfold Memory.read8
  rw [h.ready.frame _ l stack]

theorem Returned.advanced (h : Returned q m t u) (g : q.Valid) :
    u.read64 (q.child.drbg+32) = RandomBlock.nextCount q.child m :=
  h.correct.2.trans (h.ready.count_eq g)

theorem Returned.block (h : Returned q m t u) (g : q.Valid) :
    u.read64 q.pack = low (RandomBlock.reference (seed q m)) := by
  rw [← h.ready.seed_eq g]
  exact low_word h.correct.1

theorem Returned.select (h : Returned q m t u) (g : q.Valid) (room : 32 ≤ q.size) :
    u.read64 q.slot = bound q m := by
  apply RandomBlock.same64
  intro i
  have a := caller_region_contains_offset _ g.slot i.val i.isLt
  have l := fun x => g.slotLocal _ ⟨a,x⟩
  have stack := fun x => g.slotStack _ ⟨a,x⟩
  refine (h.frame _ (g.outside room _ l) stack (fun x => g.slotState _ ⟨a,g.child.inCount _ x⟩)).trans ?_
  unfold Memory.read8
  have eq : t.cells (q.slot + RandomBlock.word i.val) = m.cells (q.slot + RandomBlock.word i.val) :=
    h.ready.frame _ l stack
  change (match t.cells (q.slot + RandomBlock.word i.val) with | some (_,b) => b | none => 0#8) = _
  rw [eq]; rfl

theorem Layout.Valid.kept (g : q.Valid) (k : Nat) (lo : 32 ≤ k) (hi : k+8 ≤ q.size)
    (j : Fin 8) :
    let a := q.pack + word k + word j.val
    ¬q.child.state.Contains a ∧ ¬q.child.owned.Contains a ∧ ¬q.child.counter.Contains a := by
  dsimp only
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have fit : k+j.val < q.size := by omega
  have l := g.localAt _ fit
  refine ⟨?_,fun a => g.localStack _ ⟨l,a⟩,fun a => g.localState _ ⟨l,g.child.inCount _ a⟩⟩
  intro a
  have high : q.pack.toNat + q.size ≤ 2^64 := g.localArea
  have small : (q.pack + word (k+j.val)).toNat < q.pack.toNat + 32 := a.2
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k+j.val < 2^64 by omega),
    Nat.mod_eq_of_lt (show q.pack.toNat+(k+j.val) < 2^64 by omega)] at small
  omega

theorem Returned.localWord (h : Returned q m t u) (g : q.Valid) (k : Nat) (lo : 32 ≤ k)
    (hi : k+8 ≤ q.size) : u.read64 (q.pack + word k) = t.read64 (q.pack + word k) := by
  apply RandomBlock.same64
  intro i
  obtain ⟨a,b,c⟩ := g.kept k lo hi i
  exact h.frame _ a b c

theorem AccessAfter.text (h : AccessAfter q m t u) (g : q.Valid) (room : 32 ≤ q.size) :
    CellsOnRange u m q.wrapper.base q.wrapper.bytes := by
  intro i hi
  have a := caller_region_contains_offset _ g.wrapper i hi
  have l := fun x => g.textLocal _ ⟨a,x⟩
  exact (h.cells _ (g.outside room _ l) (fun x => g.textStack _ ⟨a,x⟩)
    (fun x => g.textState _ ⟨a,g.child.inCount _ x⟩)).trans (h.ready.text g i hi)

theorem AccessAfter.localRead (h : AccessAfter q m t u) (g : q.Valid) (acc : q.Access m)
    (i : Nat) (hi : i+8 ≤ q.size) : u.canRead (q.pack + word i) 8 = true :=
  h.read _ _ (h.ready.read _ _ (caller_region_read _ _ g.localArea acc.localRead i 8 hi))

theorem AccessAfter.slotAccess (h : AccessAfter q m t u) (g : q.Valid) (acc : q.Access m)
    (room : 32 ≤ q.size) : u.canRead q.slot 8 = true ∧ u.canWrite q.slot 8 = true := by
  have c : CellsOnRange u m q.slot 8 := by
    intro i hi
    have a := caller_region_contains_offset _ g.slot i hi
    have l := fun x => g.slotLocal _ ⟨a,x⟩
    have stack := fun x => g.slotStack _ ⟨a,x⟩
    exact (h.cells _ (g.outside room _ l) stack (fun x => g.slotState _ ⟨a,g.child.inCount _ x⟩)).trans
      (h.ready.frame _ l stack)
  rw [canRead_cells_eq _ _ _ _ c,canWrite_cells_eq _ _ _ _ c]
  constructor
  · simpa [Layout.selection] using caller_region_read m _ g.slot acc.read 0 8 (by decide : 0+8 ≤ 8)
  · simpa [Layout.selection] using caller_region_write m _ g.slot acc.write 0 8 (by decide : 0+8 ≤ 8)

end Libp2p.RandomBelow
