import Proofs.FanoutMaintainOrder

namespace Libp2p.FanoutMaintain

variable {a : Args} {p r x y : Word} {m n k i j : Nat}

theorem disjoint.flip (h : disjoint p m r n) : disjoint r n p m :=
  fun z b c => h z c b

theorem covers.slice (h : covers (p + word i) n x) (fit : i+n ≤ m) :
    covers p m x := by
  obtain ⟨j,hj,eq⟩ := h
  exact ⟨i+j, by omega, by rw [eq,word,BitVec.ofNat_add,BitVec.add_assoc]⟩

theorem covers.within (h : covers p n x) (fit : n ≤ m) : covers p m x := by
  obtain ⟨j,hj,eq⟩ := h
  exact ⟨j, by omega, eq⟩

theorem disjoint.left (h : disjoint p m r n) (fit : i+k ≤ m) :
    disjoint (p + word i) k r n :=
  fun z hz => h z (hz.slice fit)

theorem disjoint.right (h : disjoint p m r n) (fit : i+k ≤ n) :
    disjoint p m (r + word i) k := (h.flip.left fit).flip

theorem separateOffsets {i j : Nat} (p : Word)
    (left : i+m ≤ 2^64) (right : j+n ≤ 2^64) (apart : i+m ≤ j ∨ j+n ≤ i) :
    disjoint (p + word i) m (p + word j) n := by
  rintro z ⟨u,hu,rfl⟩ ⟨v,hv,eq⟩
  rw [BitVec.add_assoc,BitVec.add_assoc,word,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj p).mp eq)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at same
  omega

namespace Geometry

theorem count (g : Geometry a) : a.q.count ≤ 65536 := g.valid.capacity

theorem columnFit (_g : Geometry a) (hi : i < a.q.count) :
    a.q.stride*i+64 ≤ Candidates.columnBytes (initial a.q) := by
  have t := Nat.mul_le_mul_left a.q.stride (show i ≤ a.q.count-1 by omega)
  simp only [Candidates.columnBytes,initial,if_neg (show a.q.count ≠ 0 by omega)]
  rw [Nat.mul_comm (a.q.count-1)]
  omega

theorem indexFit (g : Geometry a) (hi : i < a.q.count) :
    a.q.stride*i+64 ≤ 2^64 := by
  have up : a.q.stride ≤ 64*65536 := g.valid.strideMax
  have t := Nat.mul_le_mul up (Nat.le_trans (Nat.le_of_lt hi) g.count)
  omega

theorem strideGap (g : Geometry a) (h : i < j) :
    a.q.stride*i+64 ≤ a.q.stride*j := by
  have lo : 64 ≤ a.q.stride := g.valid.strideMin
  have t := Nat.mul_le_mul_left a.q.stride (show i+1 ≤ j from h)
  rw [Nat.mul_succ] at t
  omega

theorem flagsApart (g : Geometry a) (hi : i < a.q.count) (hj : j < a.q.count)
    (ne : i ≠ j) : disjoint (a.flags i) 8 (a.flags j) 8 := by
  have l := g.indexFit hi
  have r := g.indexFit hj
  apply separateOffsets (i := a.q.stride*i) (j := a.q.stride*j) a.column (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · have := g.strideGap lt
    omega
  · have := g.strideGap gt
    omega

theorem flagsBackoff (g : Geometry a) (hi : i < a.q.count) (hj : j < a.q.count) :
    disjoint (a.flags i) 8 (a.flags j+16) 8 := by
  have l := g.indexFit hi
  have r := g.indexFit hj
  have addr : a.flags j + 16 = a.column + word (a.q.stride*j+16) := by
    rw [word,BitVec.ofNat_add,← BitVec.add_assoc]
    rfl
  rw [addr]
  apply separateOffsets (i := a.q.stride*i) a.column (by omega) (by omega)
  by_cases le : i ≤ j
  · have := Nat.mul_le_mul_left a.q.stride le
    omega
  · have := g.strideGap (Nat.lt_of_not_ge le)
    omega

theorem peersColumn (g : Geometry a) :
    disjoint a.peers (184*a.q.count) a.column (Candidates.columnBytes (initial a.q)) := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.1.1

theorem peersTransfer (g : Geometry a) :
    disjoint a.peers (184*a.q.count) a.transfer 64 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.1.2.1

theorem peersList (g : Geometry a) :
    disjoint a.peers (184*a.q.count) a.list 262144 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.1.2.2.1

theorem peersTopic (g : Geometry a) :
    disjoint a.peers (184*a.q.count) a.topic 456 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.1.2.2.2.1

theorem peersDrbg (g : Geometry a) :
    disjoint a.peers (184*a.q.count) a.drbg 40 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.1.2.2.2.2

theorem columnTransfer (g : Geometry a) :
    disjoint a.column (Candidates.columnBytes (initial a.q)) a.transfer 64 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.1.1

theorem columnList (g : Geometry a) :
    disjoint a.column (Candidates.columnBytes (initial a.q)) a.list 262144 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.1.2.1

theorem columnTopic (g : Geometry a) :
    disjoint a.column (Candidates.columnBytes (initial a.q)) a.topic 456 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.1.2.2.1

theorem columnDrbg (g : Geometry a) :
    disjoint a.column (Candidates.columnBytes (initial a.q)) a.drbg 40 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.1.2.2.2

theorem transferList (g : Geometry a) :
    disjoint a.transfer 64 a.list 262144 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.2.1.1

theorem transferTopic (g : Geometry a) :
    disjoint a.transfer 64 a.topic 456 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.2.1.2.1

theorem transferDrbg (g : Geometry a) :
    disjoint a.transfer 64 a.drbg 40 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.2.1.2.2

theorem listTopic (g : Geometry a) :
    disjoint a.list 262144 a.topic 456 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.2.2.1.1

theorem listDrbg (g : Geometry a) :
    disjoint a.list 262144 a.drbg 40 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.2.2.1.2

theorem topicDrbg (g : Geometry a) :
    disjoint a.topic 456 a.drbg 40 := by
  have h := g.separate
  simp [Args.buffers,List.pairwise_cons] at h
  exact h.2.2.2.2

end Geometry
end Libp2p.FanoutMaintain
