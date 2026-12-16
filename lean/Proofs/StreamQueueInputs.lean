import Proofs.StreamQueueReference

namespace Libp2p.StreamQueue
theorem inputs {load read : Word → Word} {p a : Word} {q : GSAlloc.Request}
    (v : GSAlloc.Valid q) (h : GSAlloc.Inputs load p a q) (count : read a = load a)
    (fields : ∀ i, GSAlloc.Slot q i → read (p+word i) = load (p+word i)) :
    GSAlloc.Inputs read p a q := by
  refine ⟨count.trans h.request,(fields _ (GSAlloc.offSlot v)).trans h.start,
    (fields _ (GSAlloc.sizeSlot v)).trans h.capacity,(fields _ (GSAlloc.usageSlot v)).trans h.used,
    fun k lo hi => (fields _ (GSAlloc.headSlot v hi)).trans (h.first k lo hi),?_⟩
  intro k lo hi pos hd
  exact (fields _ (GSAlloc.blockSlots v (v.free k lo hi pos hd).1).2.1).trans (h.next k lo hi pos hd)
end Libp2p.StreamQueue
