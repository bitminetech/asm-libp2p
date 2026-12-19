import Proofs.ShufflePass

namespace Libp2p.Shuffle
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
variable {q : Layout} {m t : Memory} {P : Word → Prop} {i j : Nat}

theorem Layout.Valid.shift (_g : q.Valid) (_hi : i < q.count) :
    q.addr i = q.dataPtr + word (4*q.first+4*i) := by
  simp only [Layout.addr,Layout.start,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Layout.Access.readCell (acc : q.Access m) (g : q.Valid) (hi : i < q.count) :
    m.canRead (q.addr i) 4 = true := by
  rw [g.shift hi]
  exact caller_region_read _ _ g.peers acc.read _ _ (by change _ ≤ 262144; have := g.fit; omega)

theorem Layout.Access.writeCell (acc : q.Access m) (g : q.Valid) (hi : i < q.count) :
    m.canWrite (q.addr i) 4 = true := by
  rw [g.shift hi]
  exact caller_region_write _ _ g.peers acc.write _ _ (by change _ ≤ 262144; have := g.fit; omega)

theorem Layout.Access.load (acc : q.Access m) (g : q.Valid) (i : Nat) (h : i+8 ≤ 48) :
    m.canRead (q.sp+word i) 8 = true := caller_region_read _ _ g.stack acc.stackRead _ _ h

theorem Layout.Access.store (acc : q.Access m) (g : q.Valid) (i : Nat) (h : i+8 ≤ 48) :
    m.canWrite (q.sp+word i) 8 = true := caller_region_write _ _ g.stack acc.stackWrite _ _ h

theorem Layout.Access.arg (acc : q.Access m) (g : q.Valid) (i : Nat) (h : i+8 ≤ 16) :
    m.canRead (q.rangePtr+word i) 8 = true := caller_region_read _ _ g.args acc.input _ _ h

theorem Delta.push (d : Delta q.Scratch m t) (g : q.Valid) (k : Nat) (hk : k+8 ≤ 48) (v : Word) :
    Delta q.Scratch m (t.write64 (q.sp+word k) v) :=
  d.store _ v (g.lane k hk).1 (fun p h => .inl ((g.lane k hk).2 p h))

theorem Delta.link (d : Delta q.Scratch m t) (g : q.Valid) (a v : Word)
    (ha : a = q.inner.pack+40) (sz : 48 ≤ q.inner.size) :
    Delta q.Scratch m (t.write64 a v) := by
  subst a
  have ok := g.inner.lane 40 (by omega)
  exact d.store _ v ok.1 (fun p h => .inr (.inl (ok.2 _ h)))

theorem Delta.args (d : Delta q.Scratch m t) (g : q.Valid) (k : Nat) (hk : k+8 ≤ 16) :
    t.read64 (q.rangePtr+word k) = m.read64 (q.rangePtr+word k) := by
  apply RandomBlock.cell64
  intro i
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact d.cells _ (g.range _ (caller_region_contains_offset _ g.args _ (by
    change k+i.val < 16;omega))).1

theorem Delta.drawLane (d : Delta q.DrawWrites m t) (g : q.Valid) (k : Nat) (lo : 8 ≤ k)
    (hi : k+8 ≤ 48) : t.read64 (q.sp+word k) = m.read64 (q.sp+word k) := by
  apply d.load _ (g.lane k hi).1
  intro p hp
  obtain ⟨a,b,_⟩ := g.offStack ((g.lane k hi).2 _ hp)
  rintro (h|h|h)
  · exact a h
  · exact b h
  · have span : q.sp.toNat + 48 ≤ 2^64 := g.stack
    change (q.sp + word k).toNat ≤ p.toNat ∧ _ at hp
    change _ ∧ p.toNat < q.sp.toNat + 8 at h
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show k < 2^64 by omega),
      Nat.mod_eq_of_lt (show q.sp.toNat + k < 2^64 by omega)] at hp
    omega

theorem Delta.swapLane (d : Delta q.Active m t) (g : q.Valid) (k : Nat) (hi : k+8 ≤ 48) :
    t.read64 (q.sp+word k) = m.read64 (q.sp+word k) :=
  d.load _ (g.lane k hi).1 (fun p hp => (g.offStack ((g.lane k hi).2 p hp)).2.2)

theorem address (p : Word) (i : Nat) : p + (word i <<< (2 : Nat)) = p + word (4*i) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm 4]
  simp only [word,BitVec.ofNat_mul]
  rfl

end Libp2p.Shuffle
