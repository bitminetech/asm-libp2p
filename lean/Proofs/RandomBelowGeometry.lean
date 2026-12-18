import Models.RandomBelowBounds
import Proofs.RandomBlockLocals
import UpstreamSHA.Proofs.ARM64.ImportedMemoryLocality

namespace Libp2p.RandomBelow
open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
variable {q : Layout} {m t u : Memory}

theorem low_word {block : RandomBlock.Seed} {a : Word}
    (eq : RandomBlock.OutputMatches m.read8 a block) : m.read64 a = low (RandomBlock.reference block) := by
  unfold Memory.read64
  exact congrArg₂ BitVec.append
    (congrArg₂ BitVec.append
      (congrArg₂ BitVec.append
        (congrArg₂ BitVec.append
          (congrArg₂ BitVec.append
            (congrArg₂ BitVec.append
              (congrArg₂ BitVec.append (eq 7) (eq 6)) (eq 5)) (eq 4)) (eq 3)) (eq 2)) (eq 1)) (eq 0)

theorem Layout.Valid.localAt (g : q.Valid) (i : Nat) (hi : i < q.size) :
    q.localArea.Contains (q.pack + word i) := caller_region_contains_offset _ g.localArea _ hi

theorem Layout.Valid.lane (g : q.Valid) (n : Nat) (hn : n+8 ≤ q.size) :
    (Region.mk (q.pack + word n) 8).Valid ∧
    ∀ a, (Region.mk (q.pack + word n) 8).Contains a → q.localArea.Contains a := by
  have high : q.pack.toNat + q.size ≤ 2^64 := g.localArea
  have eq : (q.pack + word n).toNat = q.pack.toNat + n := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.pack.toNat + n < 2^64 by omega)]
  constructor
  · change (q.pack + word n).toNat + 8 ≤ 2^64
    omega
  · intro a ha
    change (q.pack + word n).toNat ≤ a.toNat ∧ a.toNat < (q.pack + word n).toNat + 8 at ha
    change q.pack.toNat ≤ a.toNat ∧ a.toNat < q.pack.toNat + q.size
    constructor <;> omega

theorem Prepared.refl (q : Layout) (m : Memory) : Prepared q m m :=
  ⟨fun _ _ _ => rfl,fun _ _ => rfl,fun _ _ h => h⟩

theorem Prepared.store (h : Prepared q m t) (a v : Word) (ok : (Region.mk a 8).Valid)
    (own : ∀ p, (Region.mk a 8).Contains p → q.localArea.Contains p ∨ q.child.owned.Contains p) :
    Prepared q m (t.write64 a v) := by
  refine ⟨?_, fun p n => (canWrite_write64 t a v p n).trans (h.write p n),
    fun p n hm => canRead_write64 t a v p n (h.read p n hm)⟩
  intro p hp hs
  exact (write64_cells_outside t a p v
    (caller_outside_delta _ ok p (fun hx => (own p hx).elim hp hs))).trans (h.frame p hp hs)

theorem Prepared.push (h : Prepared q m t) (g : q.Valid) (i : Nat) (v : Word)
    (hi : i+8 ≤ q.size) : Prepared q m (t.write64 (q.pack + word i) v) :=
  h.store _ _ (g.lane _ hi).1 (fun p ha => Or.inl ((g.lane _ hi).2 p ha))

theorem Prepared.pass (h : Prepared q m t) (a : q.Access m) : q.child.Access t :=
  ⟨fun p hp => (h.write _ _).trans (a.child.dstWrite p hp),
   fun p hp => h.read _ _ (a.child.drbgRead p hp),
   fun p hp => (h.write _ _).trans (a.child.drbgWrite p hp),
   fun p hp => h.read _ _ (a.child.stackRead p hp),
   fun p hp => (h.write _ _).trans (a.child.stackWrite p hp)⟩

theorem Prepared.block (h : Prepared q m t) (_g : q.Valid) {r : Region}
    (ok : r.Valid) (l : q.localArea.Disjoint r) (s : q.child.owned.Disjoint r) :
    CellsOnRange t m r.base r.bytes :=
  fun i hi => h.frame (r.base + word i) (fun x => l _ ⟨x,caller_region_contains_offset _ ok _ hi⟩)
    (fun x => s _ ⟨x,caller_region_contains_offset _ ok _ hi⟩)

theorem Prepared.text (h : Prepared q m t) (g : q.Valid) :
    CellsOnRange t m q.wrapper.base q.wrapper.bytes :=
  h.block g g.wrapper (RandomBlock.reverse g.textLocal) (RandomBlock.reverse g.textStack)

theorem Prepared.draw (h : Prepared q m t) (g : q.Valid) :
    CellsOnRange t m q.child.wrapper.base q.child.wrapper.bytes :=
  h.block g g.child.wrapper g.localDraw g.child.stackText

theorem Prepared.sha (h : Prepared q m t) (g : q.Valid) :
    CellsOnRange t m q.child.callee.base q.child.callee.bytes :=
  h.block g g.child.callee g.localSHA g.child.stackSha

theorem Prepared.seed_eq (h : Prepared q m t) (g : q.Valid) : seed q t = seed q m := by
  have cells := h.block g g.child.drbg g.localState g.child.stackDrbg
  apply Vector.ext
  intro i hi
  simp only [seed,RandomBlock.seedAt,Vector.getElem_ofFn,Memory.read8]
  have same : t.cells (q.child.drbg + RandomBlock.word i) = m.cells (q.child.drbg + RandomBlock.word i) := cells i hi
  rw [same]

theorem Prepared.count_eq (h : Prepared q m t) (g : q.Valid) :
    RandomBlock.nextCount q.child t = RandomBlock.nextCount q.child m := by
  unfold RandomBlock.nextCount
  congr 1
  apply RandomBlock.cell64
  intro i
  have inside := g.child.inCount _ (caller_region_contains_offset _ g.child.countValid _ i.isLt)
  exact h.frame _ (fun a => g.localState _ ⟨a,inside⟩) (fun a => g.child.stackDrbg _ ⟨a,inside⟩)

theorem Prepared.localWrite (h : Prepared q m t) (g : q.Valid) (acc : q.Access m)
    (i : Nat) (fit : i+8 ≤ q.size) : t.canWrite (q.pack + word i) 8 = true :=
  (h.write _ _).trans (caller_region_write _ _ g.localArea acc.localWrite i 8 fit)

theorem finish (g : q.Valid) (pos : 0 < (bound q m).toNat)
    (advanced : t.read64 (q.child.drbg+32) = RandomBlock.nextCount q.child m)
    (rest : Frame q m.read8 t.read8) :
    Agreement q m (t.write64 q.slot (index q m)) ∧
    Frame q m.read8 (t.write64 q.slot (index q m)).read8 := by
  have stable (p : Word) (away : ¬q.selection.Contains p) :
      (t.write64 q.slot (index q m)).cells p = t.cells p :=
    write64_cells_outside _ _ _ _ (caller_outside_delta _ g.slot _ away)
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · exact RandomBlock.store_load _ _ _
  · unfold index reference
    rw [BitVec.toNat_umod]
    exact Nat.mod_lt _ pos
  · refine Eq.trans ?_ advanced
    apply RandomBlock.cell64
    intro i
    exact stable _ (fun hit => g.slotState _ ⟨hit,g.child.inCount _
      (caller_region_contains_offset _ g.child.countValid _ i.isLt)⟩)
  · intro p l s c a
    refine Eq.trans ?_ (rest _ l s c a)
    unfold Memory.read8
    rw [stable p a]

end Libp2p.RandomBelow
