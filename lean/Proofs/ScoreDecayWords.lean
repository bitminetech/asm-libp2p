import Proofs.ScoreDecaySchedule

namespace Libp2p.ScoreDecay
variable {q : Request} {x y : Nat} {m n v : Store}

theorem disjoint (valid : Valid q) (a : Fits q x) (b : Fits q y) (ne : x ≠ y)
    (p : Word) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    p + word x + word i ≠ p + word y + word j := by
  intro h
  rw [BitVec.add_assoc,BitVec.add_assoc,BitVec.add_comm p,BitVec.add_comm p] at h
  have h := congrArg (· - p) h
  simp only [BitVec.add_sub_cancel] at h
  unfold word at h
  rw [← BitVec.ofNat_add,← BitVec.ofNat_add] at h
  have h := congrArg BitVec.toNat h
  simp only [BitVec.toNat_ofNat] at h
  obtain ⟨_,_⟩ := a
  obtain ⟨_,_⟩ := b
  have := valid.size
  rw [Nat.mod_eq_of_lt (show x+i < 2^64 by omega), Nat.mod_eq_of_lt (show y+j < 2^64 by omega)] at h
  omega

theorem Snapshot.change (h : Snapshot q v m) (valid : Valid q)
    (he : ∀ k, Fits q k → n k = m k) : Snapshot q v n :=
  ⟨fun e => (he _ (valid.control e)).trans (h.control e),
    fun e => (he _ (valid.scores e)).trans (h.field e)⟩

theorem Snapshot.update (h : Snapshot q v m) (valid : Valid q) {a : Job} (slot : Slot q a)
    (op : Operation) (hw : n a.counter = op (v a.counter) (v a.factor) (v 976))
    (he : ∀ k, Fits q k → k ≠ a.counter → n k = m k) : Snapshot q (applyOne op v a) n := by
  constructor
  · intro k w e
    exact (he k (valid.control e) (valid.fixed slot e)).trans (h.control e)
  · intro k f
    by_cases eq : k = a.counter
    · subst k; simpa [applyOne,applyJob,write] using hw
    · simpa [applyOne,applyJob,write,eq] using (he k (valid.scores f) eq).trans (h.field f)

theorem present {n : Nat} (h : n < 2^64) (b : x < n) : word (n-x) ≠ 0 := by
  intro he
  have he := congrArg BitVec.toNat he
  simp [word,Nat.mod_eq_of_lt (show n-x < 2^64 by omega)] at he
  omega

theorem decrement {n : Nat} (h : x < n) : word (n-x) - 1 = word (n-(x+1)) := by
  have he : n-x = n-(x+1)+1 := by omega
  rw [he]
  simp [word,BitVec.ofNat_add,BitVec.add_sub_cancel]

theorem advancePeer (p : Word) (q : Request) (i : Nat) :
    p+word (peer q i)+184 = p+word (peer q (i+1)) := by
  simp only [peer,Nat.succ_mul,word,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem advanceTopic (p : Word) (q : Request) (j : Nat) :
    p+word (topic q j)+456 = p+word (topic q (j+1)) := by
  simp only [topic,Nat.succ_mul,word,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem advanceRow (p : Word) (q : Request) (i j : Nat) :
    p+word (row q i j)+64 = p+word (row q i (j+1)) := by
  simp only [row,← Nat.add_assoc,Nat.succ_mul,word,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem nextPeer (q : Request) (i : Nat) : row q i q.topicCount = row q (i+1) 0 := by
  simp only [row,Nat.succ_mul,Nat.add_zero]

theorem skipRow (p : Word) (q : Request) (i : Nat) :
    p+word (row q i 0)+(word q.topicCount <<< 6) = p+word (row q (i+1) 0) := by
  rw [← nextPeer]
  simp only [row,Nat.add_zero,Nat.add_mul,word,BitVec.ofNat_add,BitVec.add_assoc,BitVec.ofNat_mul,
    BitVec.shiftLeft_eq_mul_twoPow]
  rfl

end Libp2p.ScoreDecay
