import Models.OnClosedARM64Entry

namespace Libp2p.OnClosed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8]),
   (c.base+12,[.write (c.frame+24) 8]),
   (c.base+16,[.write (c.frame+32) 8])]

def searchArgsEvents (c : Call) : List Observation :=
  [(c.base+20,[])]

def loadOffsetEvents (c : Call) : List Observation :=
  [(c.base+28,[.read (c.frame+48) 8])]

def connectionEvents (c : Call) : List Observation :=
  [(c.base+40,[.read (c.frame+16) 8]),
   (c.base+44,[])]

def flagWordEvents (c : Call) : List Observation :=
  [(c.base+48,[.read (c.a.connection+8) 8]),
   (c.base+52,[])]

def headerEvents (c : Call) : List Observation :=
  [(c.base+64,[.read (c.a.connection) 8]),
   (c.base+68,[])]

def teardownArgsEvents (c : Call) : List Observation :=
  [(c.base+80,[]),
   (c.base+84,[.write (c.frame+40) 8]),
   (c.base+88,[]),
   (c.base+92,[.read (c.frame+24) 8]),
   (c.base+96,[.read (c.frame+32) 8])]

def releaseArgsEvents (c : Call) : List Observation :=
  [(c.base+104,[.read (c.frame+16) 8]),
   (c.base+108,[])]

def missEvents (c : Call) : List Observation :=
  [(c.base+32,[]),
   (c.base+36,[])]

def transportEvents (c : Call) : List Observation :=
  [(c.base+56,[]),
   (c.base+60,[])]

def closingEvents (c : Call) : List Observation :=
  [(c.base+72,[]),
   (c.base+76,[])]


end Libp2p.OnClosed.ARM64
