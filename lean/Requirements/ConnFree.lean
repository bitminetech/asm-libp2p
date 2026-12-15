import Reference.ConnFree
import Requirements.HeapFree

namespace Libp2p.ConnFree

structure Valid (q : Request) : Prop where
  heap : HeapFree.Valid q.heap
  positive : 1 ≤ q.live
  bounded : q.live ≤ 65535
  lower : 1984 ≤ q.slot
  aligned : q.slot % 8 = 0
  limit : q.slot + 1680 ≤ q.heap.start

def Inputs (load : Word → Word) (p a : Word) (q : Request) :=
  load a = word q.slot ∧ load (record p q + 128) = q.heap.offset ∧
    load (p+1584) = word q.live ∧ HeapFree.Holds load p (HeapFree.inputFields q.heap)

end Libp2p.ConnFree
