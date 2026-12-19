import Models.ShuffleGeometry
import Proofs.RandomBelowFrame
import Proofs.ShuffleOrder

namespace Libp2p.Shuffle
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
variable {q : Layout} {m t u : Memory} {P Q : Word → Prop} {i j : Nat}

theorem Delta.refl (P : Word → Prop) (m : Memory) : Delta P m m :=
  ⟨fun _ _ => rfl,fun _ _ h => h,fun _ _ h => h⟩

theorem Delta.mono (h : Delta P m t) (f : ∀ p, P p → Q p) : Delta Q m t :=
  ⟨fun p off => h.cells p (fun a => off (f p a)),h.read,h.write⟩

theorem Delta.trans (h : Delta P m t) (k : Delta P t u) : Delta P m u :=
  ⟨fun p x => (k.cells p x).trans (h.cells p x),
    fun a n x => k.read a n (h.read a n x),fun a n x => k.write a n (h.write a n x)⟩

theorem Delta.store (h : Delta P m t) (a v : Word) (valid : (Region.mk a 8).Valid)
    (f : ∀ p, (Region.mk a 8).Contains p → P p) : Delta P m (t.write64 a v) :=
  ⟨fun p off => (write64_cells_outside _ _ _ _
     (caller_outside_delta _ valid p (fun x => off (f p x)))).trans (h.cells p off),
    fun p n x => canRead_write64 _ _ _ _ _ (h.read p n x),
    fun p n x => (canWrite_write64 _ _ _ _ _).trans (h.write p n x)⟩

theorem Delta.load (h : Delta P m t) (a : Word) (valid : (Region.mk a 8).Valid)
    (f : ∀ p, (Region.mk a 8).Contains p → ¬P p) : t.read64 a = m.read64 a :=
  RandomBlock.cell64 fun i => h.cells _ (f _ (caller_region_contains_offset _ valid _ i.isLt))

theorem Layout.Valid.indexEq (g : q.Valid) (hi : i < q.count) :
    (q.addr i).toNat = q.dataPtr.toNat + 4*q.first + 4*i := by
  have := g.fit
  have high : q.dataPtr.toNat + 262144 ≤ 2^64 := g.peers
  simp only [addr,start,word,BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 4*q.first < 2^64 by omega),
    Nat.mod_eq_of_lt (show q.dataPtr.toNat + 4*q.first < 2^64 by omega),
    Nat.mod_eq_of_lt (show 4*i < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

theorem Layout.Valid.validCell (g : q.Valid) (hi : i < q.count) : (q.cell i).Valid := by
  have := g.fit
  have high : q.dataPtr.toNat + 262144 ≤ 2^64 := g.peers
  change (q.addr i).toNat + 4 ≤ 2^64
  rw [g.indexEq hi];omega

theorem Layout.Valid.member (g : q.Valid) {p : Word} (h : q.Active p) : q.peers.Contains p := by
  obtain ⟨i,hi,h⟩ := h
  have := g.fit
  change (q.addr i).toNat ≤ p.toNat ∧ p.toNat < (q.addr i).toNat + 4 at h
  rw [g.indexEq hi] at h
  change q.dataPtr.toNat ≤ p.toNat ∧ p.toNat < q.dataPtr.toNat + 262144
  omega

theorem Layout.Valid.outside (g : q.Valid) (hi : i < q.count) (hj : j < q.count)
    (ne : i ≠ j) : (q.cell i).Disjoint (q.cell j) := by
  intro p
  simp only [Region.Contains,Layout.cell,g.indexEq hi,g.indexEq hj]
  omega

theorem Layout.Valid.slot (_g : q.Valid) {p : Word} (h : q.inner.selection.Contains p) :
    q.stack.Contains p := by
  change q.sp.toNat ≤ p.toNat ∧ p.toNat < q.sp.toNat + 8 at h
  change q.sp.toNat ≤ p.toNat ∧ p.toNat < q.sp.toNat + 48
  omega

theorem Layout.Valid.offText (g : q.Valid) {p : Word} (h : q.Code p) : ¬q.Writes p := by
  obtain ⟨a,b,c,d,_⟩ := g.text p h
  rintro ((x|x)|x|x)
  · exact a x
  · exact b x
  · exact c (g.inner.child.inCount _ x)
  · exact d (g.member x)

theorem Layout.Valid.offStack (g : q.Valid) {p : Word} (h : q.stack.Contains p) :
    ¬q.Nested p ∧ ¬q.inner.child.counter.Contains p ∧ ¬q.Active p :=
  ⟨g.localStack p h,fun x => g.input p (g.inner.child.inCount _ x) (.inl h),
    fun x => (g.data p (g.member x)).1 (.inl h)⟩

theorem Layout.Valid.offPeers (g : q.Valid) {p : Word} (h : q.peers.Contains p) :
    ¬q.Scratch p ∧ ¬q.inner.child.counter.Contains p :=
  ⟨(g.data _ h).1,fun x => (g.data _ h).2 (g.inner.child.inCount _ x)⟩

theorem Layout.Valid.lane (g : q.Valid) (k : Nat) (hk : k+8 ≤ 48) :
    (Region.mk (q.sp + word k) 8).Valid ∧
    ∀ p, (Region.mk (q.sp + word k) 8).Contains p → q.stack.Contains p := by
  have high : q.sp.toNat + 48 ≤ 2^64 := g.stack
  have eq : (q.sp + word k).toNat = q.sp.toNat + k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
      Nat.mod_eq_of_lt (by omega)]
  constructor
  · change (q.sp + word k).toNat + 8 ≤ 2^64; omega
  · intro p hp
    simp only [Region.Contains,Layout.stack,eq] at hp ⊢
    omega

end Libp2p.Shuffle
