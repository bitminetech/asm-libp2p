import Reference.SeenAdd
import Requirements.SeenDropTail

namespace Libp2p.SeenAdd

structure Valid (q : Request) : Prop where
  layout : SeenArgs.Layout q.extent q.entries q.capacity q.index
  head : q.head < q.capacity
  used : q.used ≤ q.capacity
  length : 1 ≤ q.length ∧ q.length ≤ 32
  padding : ∀ i ≥ q.length, i < 32 → (key q)[i]? = some 0
  topic : q.topic.toNat < 2^32
  status : q.status = 0 ∨ q.status = 1
  remove : full q → SeenDropTail.Valid (dropRequest q) ∧ IdxDel.Valid q.deletion
  add : IdxAdd.Valid (insert q) q.cells

structure Inputs (read : Word → Word) (p a : Word) (q : Request) : Prop where
  table : read (p+1368) = word q.entries
  capacity : read (p+1376) = word q.capacity
  index : read (p+1384) = word q.index
  head : read (p+1528) = word q.head
  used : read (p+1536) = word q.used
  offset : read a = word q.index
  slots : read (a+8) = word (2*q.capacity)
  hash : read (a+16) = (insert q).hash
  entry : read (a+24) = word q.head
  span : read (a+32) = word (2*q.capacity)
  target : read (a+40) = word q.head
  stride : read (a+48) = 96
  length : read (a+56) = word q.length
  id0 : read (a+64) = q.id0
  id1 : read (a+72) = q.id1
  id2 : read (a+80) = q.id2
  id3 : read (a+88) = q.id3
  now : read (a+96) = q.now
  status : read (a+104) = q.status
  topic : read (a+112) = q.topic

end Libp2p.SeenAdd
