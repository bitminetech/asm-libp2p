import Proofs.RpcSubAppend

namespace Libp2p.RpcSub
open Arm64
set_option maxHeartbeats 3500000

variable {a : Args} {m t : Memory} {x p r : Word} {i j n : Nat}

theorem disjoint.of_span (sep : p.toNat+i ≤ r.toNat ∨ r.toNat+j ≤ p.toNat)
    (left : p.toNat+i ≤ 2^64) (right : r.toNat+j ≤ 2^64) : disjoint p i r j := by
  rintro y ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  have h := congrArg BitVec.toNat eq
  simp only [word,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show u < 2^64 by omega),
    Nat.mod_eq_of_lt (show v < 2^64 by omega),Nat.mod_eq_of_lt (show p.toNat+u < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.toNat+v < 2^64 by omega)] at h
  omega

structure Row (a : Args) (i : Nat) : Prop where
  topic : ∀ x, covers (a.topic i) 456 x → covers a.state a.extent x
  cell : ∀ x, covers (a.sub i) 64 x → covers a.state a.extent x
  apart : disjoint (a.sub i) 64 (a.topic i) 456

theorem Geometry.layout (g : Geometry a) (hi : i < a.q.entries.length) : Row a i := by
  have table := g.table
  have subs := g.subscriptions
  rw [Nat.add_mul,Nat.one_mul] at subs
  have h := g.layouts i hi
  exact ⟨fun _ hy => covers.slice (i:=a.q.table+i*456) hy (by omega),
    fun _ hy => covers.slice (i:=a.q.subscriptions+(a.q.peer*a.q.entries.length+i)*64) hy (by omega),
    disjoint.of_span h.topicApart h.cellFits h.topicFits⟩

theorem Row.edit (r : Row a i) (k : Nat) (fit : k+8 ≤ 456) :
    a.editWord (a.topic i+word k) :=
  fun _ hx => .inl (r.topic _ (hx.slice fit))

theorem Row.edit0 (r : Row a i) : a.editWord (a.topic i) :=
  fun _ hx => .inl (r.topic _ (hx.within (by decide)))

theorem Row.editCell (r : Row a i) : a.editWord (a.sub i) :=
  fun _ hx => .inl (r.cell _ (hx.within (by decide)))

theorem Args.editWord.read (h : a.editWord x) : a.readWord x := fun y hy => writesData (h y hy)

theorem Row.memberAt (r : Row a i) (h : Unchanged m t a.state a.extent)
    (input : Inputs a m.read64 m.read8) (hi : i < a.q.entries.length) :
    t.read64 (a.sub i) = member a.q i :=
  (Unchanged.whole (fun _ hx => h _ (r.cell _ (hx.within (by decide))))).trans
    (input.membership _ hi).fields.member

theorem Row.read (r : Row a i) (h : Unchanged m t a.state a.extent)
    (k : Nat) (fit : k+8 ≤ 456) :
    t.read64 (a.topic i+word k) = m.read64 (a.topic i+word k) :=
  Unchanged.whole (fun _ hx => h _ (r.topic _ (hx.slice fit)))

theorem Row.frame (r : Row a i) (h : Except m t (covers (a.topic i) 456)) :
    t.read64 (a.sub i) = m.read64 (a.sub i) :=
  Unchanged.whole (fun _ hx => h _ (r.apart _ (hx.within (by decide))))

theorem clearAway (m : Memory) (p : Word) (n : Nat) :
    Except m (zeroWords Memory.write64 m p n) (covers p (n*8)) := by
  induction n generalizing m p with
  | zero => intro x hx; rfl
  | succ n ih =>
    rw [zeroWords]
    intro x hx
    exact (ih _ _ x (fun u => hx (covers.slice (i:=8) u (by omega)))).trans
      (Except.store _ _ _ x (fun u => hx (u.within (by omega))))

theorem clearAt (m : Memory) (p : Word) (n j : Nat) (fit : j < n) (small : n*8 < 2^64) :
    (zeroWords Memory.write64 m p n).read64 (p+word (j*8)) = 0 := by
  induction n generalizing m p j with
  | zero => omega
  | succ n ih =>
    rw [zeroWords]
    cases j with
    | zero =>
      have away : disjoint p 8 (p+8) (n*8) := by
        simpa [word] using separateOffsets (i:=0) (j:=8) (m:=8) (n:=n*8) p
          (by decide) (by omega) (.inl (by decide))
      simpa [word] using ((clearAway (m.write64 p 0) (p+8) n).region away).whole.trans
        (RandomBlock.store_load m p 0)
    | succ j =>
      have adj : p + word ((j+1)*8) = p+8+word (j*8) := by
        rw [BitVec.add_assoc,show (8:Word) = word 8 from rfl,word,← BitVec.ofNat_add]
        rw [show (j+1)*8 = 8+j*8 by omega]
      rw [adj]
      exact ih _ _ j (by omega) (by omega)

def seeded (p : Word) (q : Request) (f : Fields) (m : Memory) :=
  (((m.write64 p 1).write64 (p+8) 0).write64 (p+16) (word f.topic.size)).write64
    (p+24) (Hash.digest (topic q f))

def cleared (p : Word) (q : Request) (f : Fields) (m : Memory) :=
  zeroWords Memory.write64 (seeded p q f m) (p+32) 53

theorem clearedAway (p : Word) (q : Request) (f : Fields) (m : Memory) :
    Except m (cleared p q f m) (covers p 456) := by
  intro y hy
  unfold cleared seeded
  refine (clearAway _ _ _ y (fun b => hy (covers.slice (i:=32) b (by decide)))).trans ?_
  refine (Except.store _ _ _ y (fun b => hy (covers.slice (i:=24) b (by decide)))).trans ?_
  refine (Except.store _ _ _ y (fun b => hy (covers.slice (i:=16) b (by decide)))).trans ?_
  refine (Except.store _ _ _ y (fun b => hy (covers.slice (i:=8) b (by decide)))).trans ?_
  exact Except.store _ _ _ y (fun b => hy (b.within (by decide)))

theorem installFacts (p : Word) (q : Request) (f : Fields) (m : Memory)
    (lim : (topic q f).length ≤ 256) :
    let t := install Memory.write64 Memory.write8 p q f m
    Except m t (covers p 456) ∧ t.read64 (p+312) = 0 := by
  have pub := wroteBytes (cleared p q f m) (p+32) (topic q f)
  constructor
  · intro y hy
    exact (pub y (fun b => hy (covers.slice (i:=32) b (by omega)))).trans (clearedAway p q f m y hy)
  · refine ((pub.region (separateOffsets (i:=312) (j:=32) (m:=8) _ (by decide) (by omega) (.inr (by omega)))).whole).trans ?_
    simpa [word,BitVec.add_assoc] using clearAt (seeded p q f m) (p+32) 53 35 (by decide) (by decide)

theorem Untouched.installing (h : Untouched a m t) (p : Word) (f : Fields) :
    Untouched a (install Memory.write64 Memory.write8 p a.q f m)
      (install Memory.write64 Memory.write8 p a.q f t) := by
  have clear {u w : Memory} (same : Untouched a u w) (x : Word) (n : Nat) :
      Untouched a (zeroWords Memory.write64 u x n) (zeroWords Memory.write64 w x n) := by
    induction n generalizing u w x with
    | zero => exact same
    | succ n ih => rw [zeroWords,zeroWords];exact ih (same.store _ _) _
  have copy {u w : Memory} (same : Untouched a u w) (x : Word) (bs : List UInt8) :
      Untouched a (storeBytes Memory.write8 u x bs) (storeBytes Memory.write8 w x bs) := by
    induction bs generalizing u w x with
    | nil => exact same
    | cons b bs ih =>
      rw [storeBytes,storeBytes]
      apply ih
      intro y hy
      by_cases eq : y = x
      · simp [Memory.read8,Memory.write8,eq]
      · simpa [Memory.read8,Memory.write8,eq] using same y hy
  unfold install
  apply copy
  apply clear
  repeat apply Untouched.store
  exact h


theorem Untouched.meshUpdate (h : Untouched a m t) (profile : MeshRemove.Profile)
    (q : MeshRemove.Request) (cell topic : Word) :
    Untouched a (MeshRemove.update profile q Memory.write64 cell topic m)
      (MeshRemove.update profile q Memory.write64 cell topic t) := by
  unfold MeshRemove.update ScoreMeshLeave.applyUpdate
  apply Untouched.store
  apply Untouched.store
  split
  · exact h.store _ _
  exact h

end Libp2p.RpcSub
