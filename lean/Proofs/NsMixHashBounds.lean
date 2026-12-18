import Models.NsMixHashBounds
import Proofs.NsMixHashGeometry

namespace Libp2p.NsMixHash

open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {q : Layout}

theorem Layout.Valid.localValid (g : q.Valid) : q.localArea.Valid := g.high

theorem Layout.Valid.localAt (g : q.Valid) (n : Nat) (hn : n < q.above) :
    q.localArea.Contains (q.pack + word n) := caller_region_contains_offset _ g.localValid _ hn

theorem Layout.Valid.localFree (g : q.Valid) (a : Word) (ha : q.localArea.Contains a) :
    ¬q.state.Contains a ∧ ¬q.child.Contains a := by
  refine ⟨fun h => g.stackKey _ ⟨g.inLocal _ ha,h⟩,?_⟩
  intro hit
  have ge : q.pack.toNat ≤ a.toNat := ha.1
  have lt : a.toNat < (q.pack-word q.below).toNat+q.below := hit.2
  rw [g.bottom] at lt
  have := g.low
  omega

theorem Layout.Valid.codeAt (g : q.Valid) (n : Nat) (hn : n < q.wrapper.bytes) :
    ¬q.state.Contains (q.wrapper.base + word n) ∧ ¬q.owned.Contains (q.wrapper.base + word n) :=
  ⟨fun hit => g.keyText _ ⟨hit,caller_region_contains_offset _ g.wrapper _ hn⟩,
   g.outside g.wrapper g.stackText _ hn⟩

theorem Stable.thenCall {s t : Arm64.Memory} {out : Crypto.Baseline.Memory}
    (st : Stable q s t) (g : q.Valid)
    (frame : Crypto.Baseline.PreservedOutside t.read8 out q.state q.child) :
    Frame q s.read8 out := by
  intro a key outside off
  refine (frame a key (fun h => outside (g.inChild _ h))).trans ?_
  unfold Arm64.Memory.read8
  rw [st.frame _ outside off]

theorem retained {s t : Arm64.Memory} {out : Crypto.Baseline.Memory}
    (g : q.Valid) (packed : Packed s t q.transcript q.key q.transcript)
    (frame : Crypto.Baseline.PreservedOutside t.read8 out q.state q.child)
    (j : Nat) (hj : j < 32) :
    out (q.transcript + word (24+j)) = s.read8 (q.key + word j) := by
  have a := caller_region_contains_offset _ g.transcript (24+j) (by change _ < 65592; omega)
  exact (frame _ (fun h => g.separate _ ⟨h,a⟩) (fun h => g.childInput _ ⟨h,a⟩)).trans
    (copyBlock packed.previous j hj)

theorem same64 {s t : Arm64.Memory} (p : Word)
    (h : ∀ i : Fin 8, t.read8 (p + word i.val) = s.read8 (p + word i.val)) :
    t.read64 p = s.read64 p := by
  have eq (i : Nat) (hi : i < 8) : t.read8 (p + word i) = s.read8 (p + word i) := h ⟨i,hi⟩
  unfold Arm64.Memory.read64
  rw [eq 0 (by decide), eq 1 (by decide), eq 2 (by decide), eq 3 (by decide),
      eq 4 (by decide), eq 5 (by decide), eq 6 (by decide), eq 7 (by decide)]

end Libp2p.NsMixHash
