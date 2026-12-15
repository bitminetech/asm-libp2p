import Proofs.ConnOutReference
import Proofs.SeenFindTransport

namespace Libp2p.ConnOut
open SeenFind (AtByte subrange)

theorem atAddr (p : Word) {n i : Nat} (h : i < n) : AtByte p n (address p i) := ⟨⟨i,h⟩,rfl⟩

theorem addrApart {p : Word} {i k n : Nat} (upper : k+n ≤ 2^64) (small : i < 2^64)
    (out : i < k ∨ k+n ≤ i) : ¬AtByte (address p k) n (address p i) := by
  rintro ⟨j,h⟩
  have eq := (addr_inj (i := i) (j := k+j.val) (p := p) small (by omega)).mp
    (h.trans (addr_add p k j.val))
  omega

theorem destWithin (p : Word) {q : Request} (v : Valid q) (h : fits q)
    {a : Word} (ha : AtByte (dest p q) q.message.total a) : AtByte p 1680 a := by
  have := bounded v h
  unfold dest at ha
  exact subrange 160 (by decide : 160+768 ≤ 1680) (subrange q.used this ha)

theorem sourceWithin (src : Word) {r : MsPut.Request} {i : Nat} (hi : i < r.count) :
    AtByte src r.span (address (MsPut.source src r) i) :=
  subrange r.offset (by exact Nat.le_refl r.span) (atAddr _ hi)

theorem stageChanges {M : Type} (put : M → Word → Byte → M) (store : M → Word → Word → M)
    {p : Word} {q : Request} (v : Valid q) {P : M → Prop} {m : M} (init : P m)
    (byte : ∀ t, P t → ∀ a x, AtByte p 144 a → P (put t a x))
    (word : ∀ t, P t → ∀ x, P (store t p x)) :
    P (MsPut.referenceLayout put store p q.message m) := by
  rw [← MsPut.layout_eq put store p v.1]
  let r := q.message
  have limit : 8 + r.width + r.count ≤ 144 := by
    have h : r.count + r.width ≤ 136 := (size v).2
    omega
  have body (t : M) (ht : P t) (i n : Nat) (len : i+n = r.count) :
      P (MsPut.fill r put (MsPut.dest p r) i t n) := by
    induction n generalizing t i with
    | zero => exact ht
    | succ n ih =>
      rw [MsPut.fill]
      exact ih _ (byte _ ht _ _ (subrange (8+r.width) limit (atAddr _ (by omega)))) _ (by omega)
  apply body _ _ 0 _ (Nat.zero_add _)
  apply word
  have first := byte _ init (p+8) (BitVec.ofNat 8 r.length) (atAddr (i := 8) p (by decide))
  split
  · exact first
  · exact byte _ first _ _ (atAddr (i := 9) p (by decide))

end Libp2p.ConnOut
