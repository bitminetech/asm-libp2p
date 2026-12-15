import Reference.PendFree
import Requirements.HeapFree

namespace Libp2p.PendFree

structure Valid (q : Request) : Prop where
  heap : HeapFree.Valid q.heap
  lower : 1984 ≤ q.slot
  aligned : q.slot % 8 = 0
  limit : q.slot + 96 ≤ q.heap.start

def Inputs (load : Word → Word) (p a : Word) (q : Request) :=
  load a = word q.slot ∧ load (record p q + 24) = q.heap.offset ∧
    HeapFree.Holds load p (HeapFree.inputFields q.heap)

end Libp2p.PendFree
