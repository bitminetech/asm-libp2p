import Reference.OnAccepted
import Requirements.ConnNew
import Requirements.ConnFree

namespace Libp2p.OnAccepted

structure Valid (q : Request) : Prop where
  allocation : ConnNew.Valid q.allocation
  inbound : q.allocation.flags = 0
  list : ShellEvent.Valid (action q)
  release : drop q → ConnFree.Valid q.release
  slot : drop q → q.release.slot = (offset q).toNat
  live : drop q → q.release.live = q.allocation.live.toNat + 1
  heap : drop q → q.release.heap.start = q.allocation.heap.start
  extent : drop q → q.release.heap.extent = q.allocation.heap.extent
  buffer : drop q → q.release.heap.offset = ConnNew.rx q.allocation

structure Inputs (load : Word → Word) (e a clock : Word) (q : Request) : Prop where
  time : load clock = q.allocation.now
  size : load a = word q.size
  base : load (a+8) = 24
  count : load (a+16) = word q.count
  length : 56 ≤ (load e).toNat
  kind : load (e+8) = 1
  token : load (e+16) = q.token
  addr0 : load (e+24) = q.addr0
  addr1 : load (e+32) = q.addr1
  addr2 : load (e+40) = q.addr2
  addr3 : load (e+48) = q.addr3

end Libp2p.OnAccepted
