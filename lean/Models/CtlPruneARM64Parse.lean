import Models.CtlPruneARM64Entry

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8]),
   (c.base+12,[.write (c.frame+24) 8]),
   (c.base+16,[.write (c.frame+32) 8]),
   (c.base+20,[.read (c.a.request) 8]),
   (c.base+24,[]),
   (c.base+28,[.write (c.frame+40) 8]),
   (c.base+32,[.read (c.a.request+8) 8]),
   (c.base+36,[.write (c.frame+48) 8]),
   (c.base+40,[.write (c.frame+56) 8]),
   (c.base+44,[]),
   (c.base+48,[.write (c.frame+64) 8]),
   (c.base+52,[.read (c.a.request+24) 8]),
   (c.base+56,[.write (c.frame+72) 8])]

def prepareEvents (c : Call) : List Observation :=
  [(c.base+60,[.read (c.frame+40) 8]),
   (c.base+64,[.read (c.frame+48) 8]),
   (c.base+68,[]),
   (c.base+72,[]),
   (c.base+76,[.write (c.frame+80) 8]),
   (c.base+80,[.write (c.frame+88) 8]),
   (c.base+84,[]),
   (c.base+88,[])]


end Libp2p.CtlPrune.ARM64
