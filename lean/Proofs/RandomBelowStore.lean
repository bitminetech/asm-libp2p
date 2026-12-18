import Proofs.RandomBelowFrame

namespace Libp2p.RandomBelow
open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
variable {q : Layout} {m t u : Memory}

theorem Layout.Valid.afterStore (g : q.Valid) (m : Memory) (v : Word)
    (k : Nat) (fit : k+8 ≤ q.size) :
    CellsOnRange (m.write64 q.slot v) m (q.pack + word k) 8 := by
  intro j hj
  apply write64_cells_outside
  apply caller_outside_delta _ g.slot
  intro hit
  apply g.slotLocal _ ⟨hit,?_⟩
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact g.localAt _ (by omega)

theorem Layout.Valid.afterWord (g : q.Valid) (m : Memory) (v : Word)
    (k : Nat) (fit : k+8 ≤ q.size) :
    (m.write64 q.slot v).read64 (q.pack + word k) = m.read64 (q.pack + word k) :=
  RandomBlock.cell64 (fun i => g.afterStore m v k fit i i.isLt)

theorem Layout.Valid.afterRead (g : q.Valid) (m : Memory) (v : Word)
    (k : Nat) (fit : k+8 ≤ q.size) :
    (m.write64 q.slot v).canRead (q.pack + word k) 8 = m.canRead (q.pack + word k) 8 :=
  canRead_cells_eq _ _ _ _ (g.afterStore m v k fit)

theorem Layout.Valid.afterText (g : q.Valid) (m : Memory) (v : Word) :
    CellsOnRange (m.write64 q.slot v) m q.wrapper.base q.wrapper.bytes := by
  intro i hi
  exact write64_cells_outside _ _ _ _ (caller_outside_delta _ g.slot _ fun hit =>
    g.textSlot _ ⟨caller_region_contains_offset _ g.wrapper i hi,hit⟩)

theorem Layout.Valid.offText (g : q.Valid) (j : Nat) (hj : j < q.wrapper.bytes) :
    let p := q.wrapper.base + word j
    ¬q.localArea.Contains p ∧ ¬q.child.owned.Contains p ∧ ¬q.child.counter.Contains p ∧
      ¬q.selection.Contains p := by
  have h := caller_region_contains_offset _ g.wrapper j hj
  exact ⟨fun a => g.textLocal _ ⟨h,a⟩,fun a => g.textStack _ ⟨h,a⟩,
    fun a => g.textState _ ⟨h,g.child.inCount _ a⟩,fun a => g.textSlot _ ⟨h,a⟩⟩

end Libp2p.RandomBelow
