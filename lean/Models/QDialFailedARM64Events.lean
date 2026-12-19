import Models.QDialFailedARM64Entry

namespace Libp2p.QDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8]),
   (c.base+12,[.write (c.frame+24) 8]),
   (c.base+16,[.write (c.frame+32) 8]),
   (c.base+20,[.write (c.frame+56) 8])]

def searchArgsEvents (c : Call) : List Observation :=
  [(c.base+24,[])]

def loadOffsetEvents (c : Call) : List Observation :=
  [(c.base+32,[.read (c.frame+48) 8])]

def connectionEvents (c : Call) : List Observation :=
  [(c.base+44,[.read (c.frame+16) 8]),
   (c.base+48,[])]

def flagWordEvents (c : Call) : List Observation :=
  [(c.base+52,[.read (c.a.connection+8) 8]),
   (c.base+56,[])]

def headerEvents (c : Call) : List Observation :=
  [(c.base+68,[.read (c.a.connection) 8]),
   (c.base+72,[])]

def reasonArgsEvents (c : Call) : List Observation :=
  [(c.base+84,[.read (c.frame+56) 8]),
   (c.base+88,[]),
   (c.base+92,[])]

def teardownArgsEvents (c : Call) : List Observation :=
  [(c.base+100,[.read (c.frame+16) 8]),
   (c.base+104,[]),
   (c.base+108,[.read (c.frame+24) 8]),
   (c.base+112,[.read (c.frame+32) 8])]

def releaseArgsEvents (c : Call) : List Observation :=
  [(c.base+120,[.read (c.frame+16) 8]),
   (c.base+124,[])]

def missEvents (c : Call) : List Observation :=
  [(c.base+36,[]),
   (c.base+40,[])]

def transportEvents (c : Call) : List Observation :=
  [(c.base+60,[]),
   (c.base+64,[])]

def inactiveEvents (c : Call) : List Observation :=
  [(c.base+76,[]),
   (c.base+80,[])]


end Libp2p.QDialFailed.ARM64
