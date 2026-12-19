import Models.OnDisconnectARM64Entry

namespace Libp2p.OnDisconnect.ARM64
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

def preparePeerEvents (c : Call) : List Observation :=
  [(c.base+24,[])]

def readPeerEvents (c : Call) : List Observation :=
  [(c.base+32,[.read (c.frame+48) 8])]

def getPeerEvents (c : Call) : List Observation :=
  [(c.base+44,[.read (c.frame+16) 8]),
   (c.base+48,[])]

def getPrimaryEvents (c : Call) : List Observation :=
  [(c.base+52,[.read (c.a.peer+8) 8]),
   (c.base+56,[]),
   (c.base+60,[]),
   (c.base+64,[.read (c.a.state+1296) 8]),
   (c.base+68,[])]

def savePrimaryEvents (c : Call) : List Observation :=
  [(c.base+72,[.write (c.frame+72) 8]),
   (c.base+76,[.read (c.frame+56) 8]),
   (c.base+80,[.read (c.a.input) 8])]

def setKeyEvents (c : Call) : List Observation :=
  [(c.base+84,[]),
   (c.base+88,[]),
   (c.base+92,[.write (c.frame+64) 8]),
   (c.base+96,[]),
   (c.base+100,[.write (c.frame+40) 8])]

def findArgsEvents (c : Call) : List Observation :=
  [(c.base+104,[.read (c.frame+16) 8]),
   (c.base+108,[]),
   (c.base+112,[])]

def readOtherEvents (c : Call) : List Observation :=
  [(c.base+120,[.read (c.frame+80) 8])]

def useFirstEvents (c : Call) : List Observation :=
  [(c.base+132,[.read (c.frame+72) 8])]

def closeArgsEvents (c : Call) : List Observation :=
  [(c.base+136,[.write (c.frame+48) 8]),
   (c.base+140,[.read (c.frame+16) 8]),
   (c.base+144,[]),
   (c.base+148,[.read (c.frame+24) 8]),
   (c.base+152,[.read (c.frame+32) 8])]

def readAgainEvents (c : Call) : List Observation :=
  [(c.base+160,[.read (c.frame+80) 8])]

def absentEvents (c : Call) : List Observation :=
  [(c.base+36,[]),
   (c.base+40,[])]

def chooseEvents (c : Call) : List Observation :=
  [(c.base+124,[]),
   (c.base+128,[])]

def repeatCloseEvents (c : Call) : List Observation :=
  [(c.base+164,[]),
   (c.base+168,[])]


end Libp2p.OnDisconnect.ARM64
