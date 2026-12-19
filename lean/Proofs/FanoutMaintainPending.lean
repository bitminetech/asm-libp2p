import Proofs.FanoutMaintainRebuild

namespace Libp2p.FanoutMaintain
open Arm64

variable {a : Args} {m t : Memory}

structure Pending (a : Args) (m : Memory) : Prop where
  inputs : Candidates.Inputs m.read64 m.read32 a.peers a.column (intake a.q)
  count : m.read64 a.transfer = word (retained a.q).length
  used : m.read64 a.topic = usedAfter a.q
  stride : m.read64 (a.transfer+8) = word a.q.stride
  floor : m.read64 (a.transfer+32) = a.q.floor
  now : m.read64 (a.transfer+40) = a.q.now
  seed : Seed a m.read64 m.read8
  contents : Candidates.Contents m.read32 a.list (retained a.q)

theorem Pending.fromScan (g : Geometry a) (e : Inputs a m.read64 m.read32 m.read8)
    (h : Except m t (Scanned a)) (count : t.read64 a.transfer = word (retained a.q).length)
    (used : m.read64 a.topic = usedAfter a.q)
    (contents : Candidates.Contents t.read32 a.list (retained a.q)) : Pending a t := by
  have top := Scanned.kept g h (fun x hx => g.transferTopic x (hx.within (by decide))) g.listTopic
  obtain ⟨_,stride,_,_,floor,now⟩ := e.header.1
  exact ⟨(Scanned.table g h).inputs g _ rfl rfl e.peers,count,
    (top.first (by decide)).trans used,
    (Scanned.control g h 8 (by decide) (by decide)).whole.trans stride,
    (Scanned.control g h 32 (by decide) (by decide)).whole.trans floor,
    (Scanned.control g h 40 (by decide) (by decide)).whole.trans now,
    (Scanned.gen g h).seed e.seed,contents⟩

theorem Pending.active (g : Geometry a) (e : Inputs a m.read64 m.read32 m.read8)
    (live : ¬expired a.q) (h : Except m t (Scanned a))
    (count : t.read64 a.transfer = word (Candidates.reference (intake a.q)).length)
    (contents : Candidates.Contents t.read32 a.list (Candidates.reference (intake a.q))) :
    Pending a t := by
  apply fromScan g e h
  · simpa only [retained,if_neg live] using count
  · simpa only [usedAfter,if_neg live] using e.topic.1
  · simpa only [retained,if_neg live] using contents

def release (q : Request) := (q.flags ||| q.peers) ||| q.mesh = 0

instance (q : Request) : Decidable (release q) := by unfold release; infer_instance

theorem release_iff (q : Request) : release q ↔ TopicTidy.releases q.flags q.peers q.mesh 0 := by
  simp [release,TopicTidy.releases,BitVec.or_eq_zero_iff,and_assoc]

theorem Pending.expire (g : Geometry a) (e : Inputs a m.read64 m.read32 m.read8)
    (old : expired a.q) (h : Except m t (Scanned a)) (count : t.read64 a.transfer = 0) :
    Pending a (if release a.q then t.write64 a.topic 0 else t) := by
  have none : retained a.q = [] := if_pos old
  have head : t.read64 a.transfer = word (retained a.q).length := by rw [none]; exact count
  have noItems (u : Memory) : Candidates.Contents u.read32 a.list (retained a.q) := by
    intro i x bad
    simp [none] at bad
  by_cases free : release a.q
  · rw [if_pos free]
    have tab : Table a t (t.write64 a.topic 0) :=
      ⟨keepStore _ _ (fun x hx => g.peersTopic.flip x (hx.within (by decide))),
       keepStore _ _ (fun x hx => g.columnTopic.flip x (hx.within (by decide)))⟩
    have tr : Unchanged t (t.write64 a.topic 0) a.transfer 64 :=
      keepStore _ _ (fun x hx => g.transferTopic.flip x (hx.within (by decide)))
    have gen : Unchanged t (t.write64 a.topic 0) a.drbg 40 :=
      keepStore _ _ (fun x hx => g.topicDrbg x (hx.within (by decide)))
    obtain ⟨_,stride,_,_,floor,now⟩ := e.header.1
    refine ⟨tab.inputs g _ rfl rfl ((Scanned.table g h).inputs g _ rfl rfl e.peers),
      (tr.first (by decide)).trans head,?_,?_,?_,?_,gen.seed ((Scanned.gen g h).seed e.seed),noItems _⟩
    · rw [usedAfter,if_pos old,TopicTidy.reference,if_pos ((release_iff _).mp free)]
      exact RandomBlock.store_load _ _ _
    · exact (tr.part (i := 8) (by decide)).whole.trans
        ((Scanned.control g h 8 (by decide) (by decide)).whole.trans stride)
    · exact (tr.part (i := 32) (by decide)).whole.trans
        ((Scanned.control g h 32 (by decide) (by decide)).whole.trans floor)
    · exact (tr.part (i := 40) (by decide)).whole.trans
        ((Scanned.control g h 40 (by decide) (by decide)).whole.trans now)
  · rw [if_neg free]
    apply fromScan g e h head _ (noItems _)
    rw [usedAfter,if_pos old,TopicTidy.reference,if_neg (mt (release_iff _).mpr free)]
    exact e.topic.1

theorem Pending.reset (g : Geometry a) (e : Pending a m) :
    Rebuild a (clearedAt a.q 0) (m.write64 (a.topic+296) (word (retained a.q).length)) := by
  let v := word (retained a.q).length
  have tab : Table a m (m.write64 (a.topic+296) v) :=
    ⟨keepStore m _ (g.peersTopic.flip.left (i := 296) (by decide)),
     keepStore m _ (g.columnTopic.flip.left (i := 296) (by decide))⟩
  have list := keepStore m v (g.listTopic.flip.left (i := 296) (k := 8) (by decide))
  have tr := keepStore m v (g.transferTopic.flip.left (i := 296) (k := 8) (by decide))
  have gen := keepStore m v (g.topicDrbg.left (i := 296) (k := 8) (by decide))
  have used : disjoint (a.topic+296) 8 a.topic 8 := by
    simpa [word] using separateOffsets (i := 296) (j := 0) (m := 8) (n := 8)
      a.topic (by decide) (by decide) (by decide)
  refine ⟨⟨(keepStore _ _ used).whole.trans e.used,RandomBlock.store_load _ _ _,
    (tr.part (i := 8) (by decide)).whole.trans e.stride,
    (tr.part (i := 32) (by decide)).whole.trans e.floor,
    (tr.part (i := 40) (by decide)).whole.trans e.now⟩,?_,gen.seed e.seed,?_⟩
  · have zero : clearedAt a.q 0 = a.q.rows := by funext j; simp [clearedAt]
    rw [zero]
    exact tab.inputs g (intake a.q) rfl rfl e.inputs
  · intro j x read
    have := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp read).choose
      (Nat.le_trans (retained_bound a.q) g.count)
    exact (list.part (i := 4*j) (by omega)).half.trans (e.contents j x read)

end Libp2p.FanoutMaintain
