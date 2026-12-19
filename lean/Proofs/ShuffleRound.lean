import Proofs.ShuffleSwap

namespace Libp2p.Shuffle
open Arm64 Crypto.ARM64.Imported
variable {q : Layout} {m t u v : Memory} {n : Nat}

def chosen (q : Layout) (m : Memory) (n : Nat) := pick (q.key m) (q.counter m) n

theorem chosen_lt (g : q.Valid) (m : Memory) (lo : 0 < n) (hi : n ≤ q.count) :
    chosen q m n < n := pick_lt _ _ _ lo (by have := g.fit;omega)

theorem Delta.scratch (h : Delta q.Scratch m t) : Delta q.Writes m t :=
  h.mono fun _ x => .inl x

theorem Delta.draw (g : q.Valid) (h : Delta q.DrawWrites m t) : Delta q.Writes m t :=
  h.mono fun _ x => x.elim (fun a => .inl (.inr a))
    (fun a => a.elim (fun b => .inr (.inl b)) (fun b => .inl (.inl (g.slot b))))

theorem Delta.picked (h : Delta q.Scratch m t) (g : q.Valid) :
    chosen q t n = chosen q m n := by
  rw [chosen,h.scratch.keyEq g,h.counterEq g g.input];rfl

theorem selection (q : Layout) (m : Memory) (e : m.read64 q.sp = word n) :
    RandomBelow.index q.inner m = word (chosen q m n) := by
  unfold RandomBelow.index
  rw [seed_eq, show RandomBelow.bound q.inner m = word n from e]
  simp only [chosen,pick,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem order_in (g : q.Valid) (hn : n ≤ q.count) (key : Key) (c : Word)
    (i : Nat) (hi : i < q.count) : order key c n i < q.count := by
  let k := order key c n i
  by_contra bad
  have hk : q.count ≤ k := Nat.le_of_not_gt bad
  have fixed := order_outside key c n (by have := g.fit;omega) k (by omega)
  have eq := (order_perm key c n).1 (show order key c n i = order key c n k from fixed.symm)
  omega

theorem Result.before (hn : n ≤ q.count) (g : q.Valid) (d : Delta q.Scratch m t) (r : Result q t u n) :
    Result q m u n := by
  refine ⟨d.scratch.trans r.frame,?_,?_⟩
  · rw [r.count,d.counterEq g g.input]
  · intro i hi
    rw [r.values i hi, d.scratch.keyEq g, d.counterEq g g.input]
    exact d.item g (order_in g hn _ _ i hi) (fun p hp => (g.data p hp).1)

theorem Result.stop (q : Layout) (m : Memory) (h : n ≤ 1) : Result q m m n := by
  have : n < 2 := by omega
  interval_cases n <;> exact ⟨.refl _ _,(BitVec.add_zero _).symm,fun _ _ => rfl⟩

theorem Result.step (g : q.Valid) (fit : n+2 ≤ q.count) (d : Delta q.DrawWrites m t)
    (cnt : q.counter t = q.counter m + 1)
    (r : Result q (swap q t (chosen q m (n+2)) (n+1)) u (n+1)) :
    Result q m u (n+2) := by
  let i := chosen q m (n+2)
  have lt : i < n+2 := chosen_lt g m (by omega) fit
  have hi : i < q.count := by omega
  have hj : n+1 < q.count := by omega
  have sw := swap_frame g hi hj t
  have frame := (Delta.draw g d).trans (sw.mono (Q := q.Writes) (fun _ h => .inr (.inr h)))
  have step := (sw.counterEq g (fun p a h => (g.data p (g.member h)).2 a)).trans cnt
  refine ⟨frame.trans r.frame,?_,?_⟩
  · rw [r.count,step,next_step]
  · intro j h
    rw [r.values j h,frame.keyEq g,step]
    let k := order (q.key m) (q.counter m + 1) (n+1) j
    have hk : k < q.count := order_in g (by omega) _ _ _ h
    change q.items (swap q t i (n+1)) k = q.items m (order _ _ (n+2) j)
    rw [swap_item g hi hj hk t,order,Function.comp_apply]
    apply d.item g
    · change exchange i (n+1) k < q.count
      unfold exchange
      split <;> first | omega | split <;> omega
    · intro p hp
      obtain ⟨a,b⟩ := g.offPeers hp
      rintro (h|h|h)
      · exact a (.inr h)
      · exact b h
      · exact a (.inl (g.slot h))

end Libp2p.Shuffle
