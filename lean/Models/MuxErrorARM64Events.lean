import Models.MuxErrorARM64Entry

namespace Libp2p.MuxError.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.read (c.a.input) 8]),
   (c.base+12,[]),
   (c.base+16,[.write (c.frame+16) 8]),
   (c.base+20,[.write (c.frame+24) 8])]

def prepareEvents (c : Call) : List Observation :=
  [(c.base+24,[])]


end Libp2p.MuxError.ARM64
