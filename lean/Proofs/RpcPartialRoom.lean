import Proofs.RpcPartialPayload

namespace Libp2p.RpcPartial
open Arm64
set_option maxHeartbeats 3000000
variable {a : Args} {q : Request} {f : Fields} {frame x : Word} {t m n : Memory}

theorem spaceValid (g : Geometry a) (lim : f.topic.size ≤ 256) : ShellEvent.Valid (action a.q f) := by
  have h := g.list
  refine ⟨h.header,h.aligned,h.whole,h.within,h.sizeFits,?_⟩
  simp only [action,ShellEvent.Request.length]
  omega

theorem headerSize (g : Geometry a) : 24 ≤ a.q.capacity := by
  have h : 24 ≤ a.q.first := g.list.header
  have k : a.q.first+a.q.count ≤ a.q.capacity := g.list.within
  omega

theorem roundSize (q : Request) (f : Fields) (lim : f.topic.size ≤ 256) :
    (word f.topic.size + 95) &&& (-8) = word (action q f).length := by
  have hi := CtlPrune.highBits (word f.topic.size + 95)
  have low : (word f.topic.size + 95) &&& 7 = word ((f.topic.size+95)%8) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change _ &&& (2^3-1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    simp [BitVec.toNat_add,word,Nat.mod_eq_of_lt (show f.topic.size < 2^64 by omega)]
    omega
  have eq : (action q f).length + (f.topic.size+95)%8 = f.topic.size+95 := by
    simp only [action,ShellEvent.Request.length]
    omega
  rw [low] at hi
  have total := congrArg word eq
  rw [word,BitVec.ofNat_add,BitVec.ofNat_add] at total
  exact (BitVec.add_left_inj _).mp (hi.trans total.symm)

theorem recordRoom (ok : ShellEvent.Fits (action a.q f)) (g : Geometry a) :
    a.q.first+a.q.count + (88+f.topic.size) ≤ a.q.capacity := by
  have fit : a.q.first+a.q.count ≤ a.q.capacity := g.list.within
  simp only [ShellEvent.Fits,ShellEvent.Request.room,ShellEvent.Request.cursor,ShellEvent.Request.length,action] at ok
  omega

theorem editAt (g : Geometry a) (ok : ShellEvent.Fits (action a.q f))
    (i : Nat) (fit : i+8 ≤ 88) : a.editWord (a.dest+word i) := by
  intro x hx
  have room := recordRoom ok g
  exact .inr (covers.slice (i:=a.q.first+a.q.count) (covers.slice (m:=88) hx fit) (by omega))

theorem tailAt (g : Geometry a) (ok : ShellEvent.Fits (action a.q f))
    (b : Bounded a.q.bytes.length f) (hx : covers (a.dest+88) (topic a.q f).length x) : a.writes x := by
  rw [topic_length b] at hx
  exact .inr (covers.slice (i:=a.q.first+a.q.count) (covers.slice (i:=88) hx (Nat.le_refl _)) (recordRoom ok g))

theorem roomSaved (frame : Word) (m : Memory) (p q r : Word) :
    let t := ((m.write64 (frame+488) p).write64 (frame+472) q).write64 (frame+480) r
    Unchanged m t frame 464 ∧ t.read64 (frame+488) = p ∧
      t.read64 (frame+472) = q ∧ t.read64 (frame+480) = r := by
  dsimp only
  have saved (i : Nat) (lo : 464 ≤ i) (hi : i ≤ 488) (t : Memory) (v : Word) :
      Unchanged t (t.write64 (frame+word i) v) frame 464 := by
    have eq := keepStore t v (separateOffsets (m:=8) (n:=464) (i:=i) (j:=0)
      frame (by omega) (by decide) (.inr (by omega)))
    simpa [word] using eq
  refine ⟨((saved 488 (by decide) (by decide) _ _).trans (saved 472 (by decide) (by decide) _ _)).trans
    (saved 480 (by decide) (by decide) _ _),?_,?_,RandomBlock.store_load _ _ _⟩
  · rw [readAt _ frame 480 488 _ (by decide) (by decide) (by decide),
        readAt _ frame 472 488 _ (by decide) (by decide) (by decide),RandomBlock.store_load]
  · rw [readAt _ frame 480 472 _ (by decide) (by decide) (by decide),RandomBlock.store_load]

theorem Untouched.store (h : Untouched a m t) (x v : Word) :
    Untouched a (m.write64 x v) (t.write64 x v) := by
  have byte {u w : Memory} (same : Untouched a u w) (p : Word) (b : Byte) :
      Untouched a (u.write8 p b) (w.write8 p b) := by
    intro y hy
    by_cases eq : y = p
    · simp [Memory.read8,Memory.write8,eq]
    · simpa [Memory.read8,Memory.write8,eq] using same y hy
  unfold Memory.write64
  repeat apply byte
  exact h

theorem Untouched.reserve (h : Untouched a m t) (r : ShellEvent.Request) :
    Untouched a (ShellEvent.appendRecord Memory.write64 a.actions r m)
      (ShellEvent.appendRecord Memory.write64 a.actions r t) := by
  have fill {u w : Memory} (same : Untouched a u w) (p : Word) (i k : Nat) :
      Untouched a (ShellEvent.fill Memory.write64 p i u k) (ShellEvent.fill Memory.write64 p i w k) := by
    induction k generalizing i u w with
    | zero => exact same
    | succ k ih => rw [ShellEvent.fill,ShellEvent.fill];exact ih (same.store _ _) _
  unfold ShellEvent.appendRecord
  split
  · exact fill (((h.store _ _).store _ _).store _ _) _ _ _
  · exact h

end Libp2p.RpcPartial
