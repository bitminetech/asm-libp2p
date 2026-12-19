import Proofs.FanoutMaintainFrame

namespace Libp2p.FanoutMaintain
open Arm64

structure Retained (a : Args) (m : Memory) : Prop where
  used : m.read64 a.topic = usedAfter a.q
  size : m.read64 (a.topic+296) = word (retained a.q).length
  stride : m.read64 (a.transfer+8) = word a.q.stride
  floor : m.read64 (a.transfer+32) = a.q.floor
  now : m.read64 (a.transfer+40) = a.q.now

structure Before (a : Args) (m : Memory) : Prop extends Retained a m where
  inputs : Candidates.Inputs m.read64 m.read32 a.peers a.column (initial a.q)
  seed : Seed a m.read64 m.read8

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

theorem Unchanged.first (h : Unchanged m t p n) (lo : 8 ≤ n) :
    t.read64 p = m.read64 p :=
  Unchanged.whole (fun _ hx => h _ (hx.within lo))

theorem Retained.fields (h : Retained a m)
    (topic : Unchanged m t a.topic 456) (args : Unchanged m t a.transfer 64) :
    Retained a t :=
  ⟨(topic.first (by decide)).trans h.used,(topic.part (i := 296) (by decide)).whole.trans h.size,
    (args.part (i := 8) (by decide)).whole.trans h.stride,
    (args.part (i := 32) (by decide)).whole.trans h.floor,
    (args.part (i := 40) (by decide)).whole.trans h.now⟩

theorem Drawn.mark (h : Drawn a m) (g : Geometry a) :
    Marked a 0 (m.write64 (a.topic+296) (sizeAfter a.q)).read64
      (m.write64 (a.topic+296) (sizeAfter a.q)).read32 := by
  let w := sizeAfter a.q
  have rows : Table a m (m.write64 (a.topic+296) w) :=
    ⟨keepStore m _ (g.peersTopic.flip.left (i := 296) (by decide)),
     keepStore m _ (g.columnTopic.flip.left (i := 296) (by decide))⟩
  have list := keepStore m w (g.listTopic.flip.left (i := 296) (k := 8) (by decide))
  have drbg := keepStore m w (g.topicDrbg.left (i := 296) (k := 8) (by decide))
  have used : disjoint (a.topic+296) 8 a.topic 8 := by
    simpa [word] using separateOffsets (i := 296) (j := 0) (m := 8) (n := 8)
      a.topic (by decide) (by decide) (by decide)
  refine ⟨rows.inputs g (initial a.q) rfl rfl h.inputs,?_,RandomBlock.store_load _ _ _,
    (keepStore m w used).whole.trans h.used,(drbg.part (i := 32) (by decide)).whole.trans h.counter⟩
  intro j hj
  have := Nat.lt_of_lt_of_le hj (Nat.le_trans (limit_bound a.q) g.count)
  exact (list.part (i := 4*j) (by omega)).half.trans (h.values j hj)

end Libp2p.FanoutMaintain
