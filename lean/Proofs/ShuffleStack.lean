import Proofs.ShuffleAccess

namespace Libp2p.Shuffle
open Arm64 Crypto.ARM64.Imported
variable {q : Layout} {m t v : Memory}

theorem laneOther (m : Memory) (p v : Word) (i j : Nat) (lt : i ≠ j) (h : i < 16) (fit : j < 16) :
    (m.write64 (p + word (8*i)) v).read64 (p + word (8*j)) = m.read64 (p + word (8*j)) := by
  apply RandomBlock.cell64
  intro k
  apply write64_cells_outside
  rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_comm p,BitVec.sub_eq_add_neg,BitVec.neg_add,BitVec.sub_eq_add_neg,
    ← BitVec.add_assoc,BitVec.add_assoc _ p,← BitVec.sub_eq_add_neg p p,BitVec.sub_self,
    BitVec.add_zero,← BitVec.sub_eq_add_neg,BitVec.toNat_sub,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8*j+k.val < 2^64 by omega),Nat.mod_eq_of_lt (show 8*i < 2^64 by omega)]
  omega

def prep (q : Layout) (m : Memory) (v : Word) :=
  (m.write64 q.sp v).write64 (q.sp+24) (v-1)

theorem lane0 (m : Memory) (a v : Word) :
    m.write64 (a+word 0) v = m.write64 a v := by simp [word]

theorem prep_delta (q : Layout) (g : q.Valid) (m : Memory) (v : Word) :
    Delta q.Scratch m (prep q m v) := by
  have d := (Delta.refl q.Scratch m).push g 0 (by decide) v
  rw [lane0] at d
  exact d.push g 24 (by decide) _

theorem prep_sel (q : Layout) (m : Memory) (v : Word) : (prep q m v).read64 q.sp = v := by
  have h := laneOther (m.write64 q.sp v) q.sp (v-1) 3 0 (by decide) (by decide) (by decide)
  rw [show 8*0 = 0 by decide,show q.sp + word 0 = q.sp by simp [word]] at h
  exact h.trans (RandomBlock.store_load _ _ _)

theorem prep_last (q : Layout) (m : Memory) (v : Word) :
    (prep q m v).read64 (q.sp+24) = v-1 := RandomBlock.store_load _ _ _

theorem prep_keep (q : Layout) (m : Memory) (v : Word) (i : Nat)
    (lo : 0 < i) (hi : i < 6) (ne : i ≠ 3) :
    (prep q m v).read64 (q.sp+word (8*i)) = m.read64 (q.sp+word (8*i)) := by
  have h := laneOther m q.sp v 0 i (by omega) (by decide) (by omega)
  rw [show 8*0 = 0 by decide, lane0] at h
  exact (laneOther (m.write64 q.sp v) q.sp (v-1) 3 i (by omega) (by decide) (by omega)).trans h

theorem link_keep (g : q.Valid) (a x : Word) (sz : 48 ≤ q.inner.size)
    (ha : a = q.inner.pack + 40) (m : Memory) (k : Nat) (hi : k+8 ≤ 48) :
    (m.write64 a x).read64 (q.sp+word k) = m.read64 (q.sp+word k) := by
  subst a
  have ok := g.inner.lane 40 (by omega)
  have d : Delta q.Nested m (m.write64 (q.inner.pack+40) x) :=
    (Delta.refl _ _).store _ _ ok.1 (fun p h => .inl (ok.2 p h))
  exact d.load _ (g.lane k hi).1 (fun p h => g.localStack p ((g.lane k hi).2 p h))

structure Slots (q : Layout) (m : Memory) : Prop where
  drbg : m.read64 (q.sp+8) = q.drbg
  base : m.read64 (q.sp+16) = q.start

theorem Slots.prepared (h : Slots q m) (w : Word) : Slots q (prep q m w) :=
  ⟨(prep_keep q m w 1 (by decide) (by decide) (by decide)).trans h.drbg,
    (prep_keep q m w 2 (by decide) (by decide) (by decide)).trans h.base⟩

theorem Slots.draw (h : Slots q m) (g : q.Valid) (d : Delta q.DrawWrites m t) : Slots q t :=
  ⟨(d.drawLane g 8 (by decide) (by decide)).trans h.drbg,
   (d.drawLane g 16 (by decide) (by decide)).trans h.base⟩

theorem Slots.swap (h : Slots q m) (g : q.Valid) (d : Delta q.Active m t) : Slots q t :=
  ⟨(d.swapLane g 8 (by decide)).trans h.drbg,
   (d.swapLane g 16 (by decide)).trans h.base⟩

def setup (q : Layout) (m : Memory) :=
  (m.write64 (q.sp+8) q.drbg).write64 (q.sp+16) q.start

theorem setup_delta (g : q.Valid) (m : Memory) : Delta q.Scratch m (setup q m) :=
  ((Delta.refl _ _).push g 8 (by decide) _).push g 16 (by decide) _

theorem setup_slots (q : Layout) (m : Memory) : Slots q (setup q m) :=
  ⟨(laneOther (m.write64 (q.sp+8) q.drbg) q.sp q.start 2 1 (by decide) (by decide)
    (by decide)).trans (RandomBlock.store_load _ _ _),RandomBlock.store_load _ _ _⟩

theorem setup_keep (q : Layout) (m : Memory) (i : Nat) (lo : 4 ≤ i) (hi : i < 6) :
    (setup q m).read64 (q.sp+word (8*i)) = m.read64 (q.sp+word (8*i)) :=
  (laneOther (m.write64 (q.sp+8) q.drbg) q.sp q.start 2 i (by omega) (by decide)
    (by omega)).trans (laneOther _ _ _ 1 i (by omega) (by decide) (by omega))


end Libp2p.Shuffle
