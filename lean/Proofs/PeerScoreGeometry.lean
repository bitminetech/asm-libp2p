import Requirements.PeerScore

namespace Libp2p.PeerScore

variable {a : Args}

theorem Geometry.header (g : Geometry a) : 2008 ≤ a.extent :=
  Nat.le_trans g.peers.offsetAfterHeader (Nat.le_trans (Nat.le_add_right _ _) g.peers.tableFits)

theorem Geometry.colocation (g : Geometry a) :
    IpCount.Geometry a.state.toNat a.extent a.peers a.q.entries.length :=
  ⟨g.stateAligned,g.peers.offsetAligned,g.peers.offsetAfterHeader,g.peers.countBound,
    g.peers.tableFits,g.stateRange⟩

theorem Geometry.countSmall (g : Geometry a) : (count a.q).toNat ≤ 65535 := by
  have h := Nat.le_trans (IpCount.reference_le_length a.q.address a.q.entries) g.peers.countBound
  unfold PeerAt.maxPeers at h
  unfold count word
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact h

theorem Geometry.peerIndex (g : Geometry a) :
    PeerIdx.RecordOffset a.peers a.q.entries.length (PeerAt.slotOffset a.peers a.index) :=
  ⟨a.index,g.peer,rfl⟩

theorem Geometry.peerSlot (g : Geometry a) :
    PeerAt.slotOffset a.peers a.index + 184 ≤ a.extent ∧
    PeerAt.slotOffset a.peers a.index % 8 = 0 :=
  ⟨PeerAt.recordFits g.peers g.peer,PeerAt.aligned g.peers _⟩

theorem Geometry.headerRead (g : Geometry a) {k : Nat} (h : k + 8 ≤ 2008) :
    a.readable (a.state+word k) 8 := .inl ⟨k,Nat.le_trans h g.header,rfl⟩

theorem Geometry.peerRead (g : Geometry a) {k n : Nat} (h : k+n ≤ 184) :
    a.readable (a.peer+word k) n := by
  refine .inl ⟨PeerAt.slotOffset a.peers a.index + k,?_,?_⟩
  · rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left h _) g.peerSlot.1
  · simp only [Args.peer,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Geometry.topicRead (g : Geometry a) {i k : Nat} (hi : i < a.q.topicCount)
    (hk : k+8 ≤ 456) : a.readable (a.topic i + word k) 8 := by
  refine .inl ⟨TopicAt.slotOffset a.table i + k,?_,?_⟩
  · rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hk _) (TopicAt.recordFits g.topics hi)
  · simp only [Args.topic,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Geometry.paramsRead (g : Geometry a) {i k : Nat} (hi : i < a.q.topicCount)
    (hk : k+8 ≤ 136) : a.readable (a.params i + word k) 8 := by
  have h := g.topicRead (k:=320+k) hi (by omega)
  simpa only [Args.topic, Args.params, Params.paramsOffset, Params.paramsField,
    word, BitVec.ofNat_add, BitVec.add_assoc] using h

theorem Geometry.cellRead (g : Geometry a) {i k : Nat} (hi : i < a.q.topicCount)
    (hk : k+8 ≤ 64) : a.readable (a.cell i + word k) 8 := by
  refine .inl ⟨PeerTopicAt.slotOffset a.rows a.q.topicCount a.index i + k,?_,?_⟩
  · rw [Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add_left hk _) (PeerTopicAt.recordFits g.rows g.peer hi)
  · simp only [Args.cell,word,BitVec.ofNat_add,BitVec.add_assoc]

theorem Geometry.spanRead (g : Geometry a) {p : Word} {n : Nat} (h : a.readable p n) :
    p.toNat + n ≤ 2^64 ∧ ∀ x, covers p n x → a.data x := by
  rcases h with ⟨i,bound,rfl⟩ | ⟨rfl,rfl⟩
  · have fit := g.stateRange
    constructor
    · rw [BitVec.toNat_add,word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show i < 2^64 by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rintro x ⟨k,hk,rfl⟩
      exact .inl ⟨i+k,by omega,by simp only [word,BitVec.ofNat_add,BitVec.add_assoc]⟩
  · exact ⟨g.timeRange,fun _ hx => .inr (.inl hx)⟩

end Libp2p.PeerScore
