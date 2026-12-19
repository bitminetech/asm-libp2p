import Models.CtlPruneARM64Scan

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def testEvents (c : Call) : List Observation :=
  [(c.base+92,[.read (c.frame+80) 8]),
   (c.base+96,[]),
   (c.base+100,[])]

def advanceEvents (c : Call) : List Observation :=
  [(c.base+104,[.read (c.frame+40) 8]),
   (c.base+108,[.read (c.frame+48) 8]),
   (c.base+112,[.read (c.frame+120) 8]),
   (c.base+116,[]),
   (c.base+120,[.write (c.frame+40) 8]),
   (c.base+124,[]),
   (c.base+128,[.write (c.frame+48) 8]),
   (c.base+132,[.read (c.frame+88) 8]),
   (c.base+136,[.read (c.frame+96) 8]),
   (c.base+140,[.read (c.frame+104) 8])]


end Libp2p.CtlPrune.ARM64
