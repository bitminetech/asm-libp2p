import Requirements.StreamFree

namespace Libp2p.StreamFree

theorem Valid.room {q : Request} (_v : Valid q) : q.reset.heap.start ≤ q.extent := by
  unfold Request.extent HeapFree.Request.extent
  omega

theorem Valid.slotFit {q : Request} (v : Valid q) : q.reset.slot+368 ≤ q.extent :=
  Nat.le_trans v.reset.limit v.room

theorem Valid.connFit {q : Request} (v : Valid q) : conn q+1680 ≤ q.extent := by
  have own := v.owner
  have rows := v.rows
  have records := v.records
  have room := v.room
  omega

theorem Valid.leftFit {q : Request} (v : Valid q) : left q+8 ≤ q.extent := by
  have conn := v.connFit
  have rows := v.rows
  have records := v.records
  have room := v.room
  have := v.prev
  unfold left
  split
  · omega
  · exact (by have := this.resolve_left (by assumption); omega)

theorem Valid.rightFit {q : Request} (v : Valid q) : right q+8 ≤ q.extent := by
  have rows := v.rows
  have records := v.records
  have room := v.room
  have conn := v.connFit
  have := v.next
  unfold right
  split
  · omega
  · exact (by have := this.resolve_left (by assumption); omega)

theorem Valid.gossipFit {q : Request} (v : Valid q) : gossip q+184 ≤ q.extent := by
  have conn := v.connFit
  have records := v.records
  have room := v.room
  have peer := v.peer
  unfold gossip
  split
  · rename_i h
    have peer := v.peer.resolve_left h.2
    omega
  · omega

end Libp2p.StreamFree
