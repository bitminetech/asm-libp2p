import Proofs.FanoutListFrame

namespace Libp2p.FanoutList
open Arm64

structure Retained (a : Args) (m : Memory) : Prop where
  stamp : m.read64 (a.topic+304) = a.q.now
  stride : m.read64 (a.transfer+8) = word a.q.stride
  refuse : m.read64 (a.transfer+24) = 0
  now : m.read64 (a.transfer+40) = a.q.now

structure Ready (a : Args) (m : Memory) : Prop extends Retained a m where
  inputs : Candidates.Inputs m.read64 m.read32 a.peers a.column (finalScan a.q)
  size : m.read64 (a.topic+296) = sizeAfter a.q
  counter : m.read64 (a.drbg+32) = counterAfter a.q

structure Before (a : Args) (m : Memory) : Prop extends Retained a m where
  inputs : Candidates.Inputs m.read64 m.read32 a.peers a.column (initial a.q)
  seed : Seed a m.read64 m.read8

structure Started (a : Args) (m : Memory) : Prop extends Before a m where
  header : Transfer a m.read64
  previous : m.read64 (a.topic+296) = a.q.previous

structure Choosing (a : Args) (m : Memory) : Prop extends Before a m where
  transfer : Candidates.Transfer m.read64 a.transfer (initial a.q)

structure Collected (a : Args) (m : Memory) : Prop extends Before a m where
  contents : Candidates.Contents m.read32 a.list (pool a.q)
  count : m.read64 a.transfer = word (pool a.q).length

structure Drawn (a : Args) (m : Memory) : Prop extends Retained a m where
  inputs : Candidates.Inputs m.read64 m.read32 a.peers a.column (initial a.q)
  values : ∀ j, j < limit a.q → m.read32 (a.item j) = permuted a.q j
  counter : m.read64 (a.drbg+32) = counterAfter a.q

def Scanned (a : Args) (x : Word) :=
  covers a.transfer 8 x ∨ covers a.list (4*a.q.count) x

def Reordered (a : Args) (x : Word) :=
  covers (a.drbg+32) 8 x ∨ covers a.list (4*a.q.count) x

variable {a : Args} {m t : Memory} {p v : Word} {n : Nat}

theorem Retained.carry (h : Retained a m)
    (stamp : Unchanged m t (a.topic+304) 8)
    (stride : Unchanged m t (a.transfer+8) 8)
    (refuse : Unchanged m t (a.transfer+24) 8)
    (now : Unchanged m t (a.transfer+40) 8) : Retained a t :=
  ⟨stamp.whole.trans h.stamp,stride.whole.trans h.stride,
    refuse.whole.trans h.refuse,now.whole.trans h.now⟩

theorem Retained.fields (h : Retained a m)
    (topic : Unchanged m t a.topic 456) (args : Unchanged m t a.transfer 48) :
    Retained a t :=
  h.carry (topic.part (i := 304) (by decide)) (args.part (i := 8) (by decide))
    (args.part (i := 24) (by decide)) (args.part (i := 40) (by decide))

theorem start (g : Geometry a) (h : Inputs a m.read64 m.read32 m.read8)
    (tab : Table a m t) (args : Unchanged m t a.transfer 48)
    (topic : Unchanged m t a.topic 456) (gen : Unchanged m t a.drbg 40) :
    Started a (t.write64 (a.topic+304) a.q.now) := by
  let u := t.write64 (a.topic+304) a.q.now
  have keep : Unchanged m u a.transfer 48 :=
    args.trans (keepStore t _ (g.transferTopic.flip.left (i := 304) (by decide)))
  have rows : Table a m u :=
    ⟨tab.1.trans (keepStore t _ (g.peersTopic.flip.left (i := 304) (by decide))),
     tab.2.trans (keepStore t _ (g.columnTopic.flip.left (i := 304) (by decide)))⟩
  have seed : Unchanged m u a.drbg 40 :=
    gen.trans (keepStore t _ (g.topicDrbg.left (i := 304) (by decide)))
  have previous : Unchanged m u (a.topic+296) 8 :=
    (topic.part (i := 296) (by decide)).trans (keepStore t _
      (separateOffsets (i := 304) (j := 296) a.topic (by decide) (by decide) (by decide)))
  obtain ⟨cnt,st,d,r,f,w⟩ := h.header
  have stride := (keep.part (i := 8) (k := 8) (by decide)).whole.trans st
  have refuse := (keep.part (i := 24) (k := 8) (by decide)).whole.trans r
  have now := (keep.part (i := 40) (k := 8) (by decide)).whole.trans w
  have count : u.read64 a.transfer = word a.q.count :=
    (Unchanged.whole (fun x hx => keep x (hx.within (by decide)))).trans cnt
  exact ⟨⟨⟨RandomBlock.store_load _ _ _,stride,refuse,now⟩,
    rows.inputs g _ rfl rfl h.peers,seed.seed h.seed⟩,
    ⟨count,stride,(keep.part (i := 16) (by decide)).whole.trans d,refuse,
      (keep.part (i := 32) (by decide)).whole.trans f,now⟩,previous.whole.trans h.previous⟩

theorem Started.saved (h : Started a m) (old : a.q.previous ≠ 0) : Ready a m := by
  refine ⟨h.toRetained,?_,?_,?_⟩
  · unfold finalScan
    rw [rows_saved old]
    exact h.inputs
  · rw [sizeAfter,if_neg old]
    exact h.previous
  · rw [counterAfter,if_neg old]
    exact h.seed.1

theorem Started.choose (h : Started a m) (g : Geometry a) :
    Choosing a (m.write64 (a.transfer+16) 0) := by
  let u := m.write64 (a.transfer+16) 0
  have keep (k : Nat) (hk : k+8 ≤ 48) (apart : k+8 ≤ 16 ∨ 24 ≤ k) :
      Unchanged m u (a.transfer+word k) 8 :=
    keepStore m _ (separateOffsets (i := 16) a.transfer (by decide) (by omega) (by omega))
  have topic := keepStore m 0 (g.transferTopic.left (i := 16) (k := 8) (by decide))
  have retain := h.toRetained.carry (topic.part (i := 304) (by decide))
    (keep 8 (by decide) (by decide)) (keep 24 (by decide) (by decide)) (keep 40 (by decide) (by decide))
  have rows : Table a m u :=
    ⟨keepStore m _ (g.peersTransfer.flip.left (i := 16) (by decide)),
     keepStore m _ (g.columnTransfer.flip.left (i := 16) (by decide))⟩
  have seed := keepStore m 0 (g.transferDrbg.left (i := 16) (k := 8) (by decide))
  have cnt := (keep 0 (by decide) (by decide)).whole
  rw [show word 0 = 0#64 from rfl,BitVec.add_zero] at cnt
  exact ⟨⟨retain,rows.inputs g _ rfl rfl h.inputs,seed.seed h.seed⟩,
    ⟨cnt.trans h.header.1,retain.stride,RandomBlock.store_load _ _ _,retain.refuse,
      (keep 32 (by decide) (by decide)).whole.trans h.header.2.2.2.2.1,retain.now⟩⟩

theorem Drawn.mark (h : Drawn a m) (g : Geometry a) :
    Marked a 0 (m.write64 (a.topic+296) (word (limit a.q))).read64
      (m.write64 (a.topic+296) (word (limit a.q))).read32 := by
  let w := word (limit a.q)
  have rows : Table a m (m.write64 (a.topic+296) w) :=
    ⟨keepStore m _ (g.peersTopic.flip.left (i := 296) (by decide)),
     keepStore m _ (g.columnTopic.flip.left (i := 296) (by decide))⟩
  have list := keepStore m w (g.listTopic.flip.left (i := 296) (k := 8) (by decide))
  have args := keepStore m w (g.transferTopic.flip.left (i := 296) (k := 8) (by decide))
  have drbg := keepStore m w (g.topicDrbg.left (i := 296) (k := 8) (by decide))
  have stamp := keepStore m w (separateOffsets (i := 296) (j := 304) (m := 8) (n := 8)
    a.topic (by decide) (by decide) (by decide))
  refine ⟨rows.inputs g (initial a.q) rfl rfl h.inputs,?_,RandomBlock.store_load _ _ _,
    stamp.whole.trans h.stamp,(drbg.part (i := 32) (by decide)).whole.trans h.counter,
    (args.part (i := 8) (by decide)).whole.trans h.stride,
    (args.part (i := 24) (by decide)).whole.trans h.refuse,
    (args.part (i := 40) (by decide)).whole.trans h.now⟩
  intro j hj
  have := Nat.lt_of_lt_of_le hj (Nat.le_trans (limit_bound a.q) g.count)
  exact (list.part (i := 4*j) (by omega)).half.trans (h.values j hj)

end Libp2p.FanoutList
