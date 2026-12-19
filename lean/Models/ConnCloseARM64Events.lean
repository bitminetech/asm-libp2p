import Models.ConnCloseARM64Entry

namespace Libp2p.ConnClose.ARM64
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

def selectEvents (c : Call) : List Observation :=
  [(c.base+24,[.read (c.a.input+8) 8]),
   (c.base+28,[]),
   (c.base+32,[.read (c.a.connection) 8]),
   (c.base+36,[]),
   (c.base+40,[])]

def getSlotEvents (c : Call) : List Observation :=
  [(c.base+56,[.read (c.frame+16) 8]),
   (c.base+60,[.read (c.frame+56) 8]),
   (c.base+64,[]),
   (c.base+68,[.read ((c.a.input + 8)) 8]),
   (c.base+72,[])]

def readGenEvents (c : Call) : List Observation :=
  [(c.base+76,[.read (c.a.connection) 8]),
   (c.base+80,[]),
   (c.base+84,[])]

def sevenEvents (c : Call) : List Observation :=
  [(c.base+88,[])]

def prepareMarkEvents (c : Call) : List Observation :=
  [(c.base+92,[]),
   (c.base+96,[])]

def markEvents (c : Call) : List Observation :=
  [(c.base+100,[.write (c.a.connection) 8]),
   (c.base+104,[])]

def notifyArgsEvents (c : Call) : List Observation :=
  [(c.base+112,[.read (c.frame+16) 8]),
   (c.base+116,[.read (c.frame+56) 8]),
   (c.base+120,[.read (c.a.input+8) 8]),
   (c.base+124,[]),
   (c.base+128,[.read (c.frame+24) 8]),
   (c.base+132,[])]

def skipPhaseEvents (c : Call) : List Observation :=
  [(c.base+44,[]),
   (c.base+48,[])]


end Libp2p.ConnClose.ARM64
