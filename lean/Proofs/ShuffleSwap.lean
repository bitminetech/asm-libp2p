import Proofs.ShuffleGeometry

namespace Libp2p.Shuffle
open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (Region)
variable {q : Layout} {m t u : Memory} {P : Word → Prop} {i j k : Nat}

theorem Delta.item (d : Delta P m t) (g : q.Valid) (hi : i < q.count)
    (off : ∀ p, q.peers.Contains p → ¬P p) : q.items t i = q.items m i := by
  have same (j : Nat) (hj : j < 4) : t.read8 (q.addr i + word j) = m.read8 (q.addr i + word j) := by
    have h := caller_region_contains_offset _ (g.validCell hi) j hj
    have e : t.cells (q.addr i + word j) = m.cells (q.addr i + word j) :=
      d.cells _ (off _ (g.member ⟨i,hi,h⟩))
    unfold Memory.read8
    rw [e]
  unfold Layout.items Memory.read32
  rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide)]

theorem Delta.put (d : Delta q.Active m t) (g : q.Valid) (hi : i < q.count) (x : Peer) :
    Delta q.Active m (t.write32 (q.addr i) x) := by
  refine ⟨?_,fun a n h => canRead_write32 _ _ _ _ _ (d.read a n h),
    fun a n h => (canWrite_write32 _ _ _ _ _).trans (d.write a n h)⟩
  intro a off
  exact (write32_cells_outside _ _ _ _
    (caller_outside_delta _ (g.validCell hi) a (fun h => off ⟨i,hi,h⟩))).trans (d.cells a off)

theorem swap_frame (g : q.Valid) (hi : i < q.count) (hj : j < q.count) (m : Memory) :
    Delta q.Active m (swap q m i j) :=
  ((Delta.refl q.Active m).put g hi _).put g hj _

theorem distinct (g : q.Valid) (hi : i < q.count) (hj : j < q.count) (h : i ≠ j)
    (m : Memory) (x : Peer) :
    (m.write32 (q.addr i) x).read32 (q.addr j) = m.read32 (q.addr j) :=
  read32_write32_outside _ _ _ _ fun b => caller_outside_delta _ (g.validCell hi) _
    (fun hit => g.outside hi hj h _ ⟨hit,caller_region_contains_offset _ (g.validCell hj) _ b.isLt⟩)

theorem swap_item (g : q.Valid) (hi : i < q.count) (hj : j < q.count)
    (hk : k < q.count) (m : Memory) :
    q.items (swap q m i j) k = q.items m (exchange i j k) := by
  unfold swap Layout.items exchange
  by_cases eq : k = j
  · subst k
    rw [read32_write32]
    split
    · subst i; rfl
    · simp
  rw [distinct g hj hk (Ne.symm eq)]
  split
  · subst k; rw [read32_write32]
  · rename_i ne
    rw [distinct g hi hk (Ne.symm ne)]

theorem seed_eq (q : Layout) (m : Memory) :
    RandomBelow.seed q.inner m = seed (q.key m) (q.counter m) := by
  apply Vector.ext
  intro i hi
  simp only [RandomBelow.seed,RandomBlock.seedAt, seed, Vector.getElem_ofFn]
  split
  · simp only [Layout.key,Vector.getElem_ofFn,Layout.drbg]
  · rename_i big
    let j : Fin 8 := ⟨i-32,by omega⟩
    have w := RandomBlock.readByte m (q.drbg+32) j
    have idx : q.drbg + 32 + word j.val = q.drbg + word i := by
      change q.drbg + word 32 + word j.val = _
      rw [BitVec.add_assoc,← BitVec.ofNat_add,show 32+j.val=i by dsimp [j]; omega]
    rw [idx] at w
    rw [Nat.mul_comm (i-32)]
    exact congrArg UInt8.ofBitVec w.symm

theorem Delta.keyEq (d : Delta q.Writes m t) (g : q.Valid) : q.key t = q.key m := by
  apply Vector.ext
  intro i hi
  have arg := caller_region_contains_offset _ g.inner.child.drbg i (by change i < 40;omega)
  have off : ¬q.Writes (q.drbg + word i) := by
    rintro (a|a|a)
    · exact g.input _ arg a
    · have span : q.drbg.toNat + 40 ≤ 2^64 := g.inner.child.drbg
      change (q.drbg+32).toNat ≤ (q.drbg+word i).toNat ∧ _ at a
      have low := a.1
      rw [BitVec.toNat_add,BitVec.toNat_add,BitVec.toNat_ofNat,
        show (32 : Word).toNat = 32 from rfl,Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (show q.drbg.toNat + 32 < 2^64 by omega),
        Nat.mod_eq_of_lt (show q.drbg.toNat + i < 2^64 by omega)] at low
      omega
    · exact (g.data _ (g.member a)).2 arg
  simp only [Layout.key,Vector.getElem_ofFn,Memory.read8,d.cells _ off]

theorem Delta.counterEq (d : Delta P m t) (g : q.Valid)
    (off : ∀ p, q.inner.child.input.Contains p → ¬P p) : q.counter t = q.counter m :=
  d.load _ g.inner.child.countValid (fun p h => off p (g.inner.child.inCount p h))

end Libp2p.Shuffle
