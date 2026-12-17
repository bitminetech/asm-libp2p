import Reference.McPut
import Requirements.McDropTail

namespace Libp2p.McPut

structure Valid (q : Request) : Prop where
  layout : McArgs.Layout q.heap.start q.entries q.capacity q.index (stride q)
  heapExtent : q.extent = q.heap.extent
  words : 1 ≤ q.tx ∧ q.tx ≤ 2048
  head : q.head < q.capacity
  used : q.used ≤ q.capacity
  length : 1 ≤ q.length ∧ q.length ≤ 32
  padding : ∀ i ≥ q.length, i < 32 → (key q)[i]? = some 0
  topic : q.topic.toNat < 2^32
  deletionStride : full q → q.deletion.stride = stride q
  remove : full q → McDropTail.Valid (dropRequest q) ∧ IdxDel.Valid q.deletion
  add : IdxAdd.Valid (insert q) q.cells

structure Inputs (read : Word → Word) (p a : Word) (q : Request) : Prop where
  table : read (p+1392) = word q.entries
  capacity : read (p+1400) = word q.capacity
  index : read (p+1408) = word q.index
  width : read (p+1416) = word (stride q)
  head : read (p+1544) = word q.head
  used : read (p+1552) = word q.used
  window : read (p+1568) = q.window
  offset : read a = word q.index
  slots : read (a+8) = word (2*q.capacity)
  hash : read (a+16) = (insert q).hash
  entry : read (a+24) = word q.head
  victim : full q → read (a+32) = q.heap.offset
  span : read (a+40) = word (2*q.capacity)
  target : read (a+48) = word q.head
  size : read (a+56) = word (stride q)
  destination : read (a+64) = word (position q)
  length : read (a+72) = word q.length
  id0 : read (a+80) = q.id0
  id1 : read (a+88) = q.id1
  id2 : read (a+96) = q.id2
  id3 : read (a+104) = q.id3
  topic : read (a+112) = q.topic
  data : read (a+120) = q.payload
  dataLength : read (a+128) = q.dataLength
  stamp : read (a+136) = q.window

end Libp2p.McPut
