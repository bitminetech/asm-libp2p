import Models.FanoutListARM64Entry

namespace Libp2p.FanoutList.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8,.write (c.frame+24) 8]),
   (c.base+12,[.write (c.frame+32) 8,.write (c.frame+40) 8]),
   (c.base+16,[.write (c.frame+48) 8,.write (c.frame+56) 8]),
   (c.base+20,[.read (c.a.transfer) 8]),
   (c.base+24,[.read (c.a.transfer+16) 8]),
   (c.base+28,[.write (c.frame+64) 8,.write (c.frame+72) 8]),
   (c.base+32,[.read (c.a.transfer+40) 8]),
   (c.base+36,[.write (c.a.topic+304) 8]),
   (c.base+40,[.read (c.a.topic+296) 8]),
   (c.base+44,[])]

def chooseEvents (c : Call) : List Observation :=
  [(c.base+48,[.write (c.a.transfer+16) 8]),
   (c.base+52,[])]

def setupEvents (c : Call) : List Observation :=
  [(c.base+56,[.read (c.frame+32) 8,.read (c.frame+40) 8]),
   (c.base+60,[.read (c.a.transfer) 8]),
   (c.base+64,[.write (c.frame+80) 8,.write (c.frame+88) 8]),
   (c.base+68,[]),
   (c.base+72,[.read (c.frame+56) 8]),
   (c.base+76,[])]

def compareEvents (c : Call) : List Observation :=
  [(c.base+80,[.read (c.frame+16) 8,.read (c.frame+24) 8]),
   (c.base+84,[.read (c.frame+32) 8,.read (c.frame+40) 8]),
   (c.base+88,[.read (c.frame+48) 8]),
   (c.base+92,[.read (c.frame+72) 8]),
   (c.base+96,[.read (c.frame+88) 8]),
   (c.base+100,[]),
   (c.base+104,[])]

def lowerEvents (c : Call) : List Observation :=
  [(c.base+108,[])]

def resumeEvents (c : Call) : List Observation :=
  [(c.base+112,[.write (c.a.topic+296) 8]),
   (c.base+116,[.read (c.a.transfer+8) 8]),
   (c.base+120,[])]

def visitEvents (c : Call) (j : Nat) : List Observation :=
  [(c.base+124,[]),
   (c.base+128,[]),
   (c.base+132,[.read (c.a.item j) 4]),
   (c.base+136,[]),
   (c.base+140,[.read (c.a.flags (permuted c.a.q j).toNat) 8]),
   (c.base+144,[]),
   (c.base+148,[.write (c.a.flags (permuted c.a.q j).toNat) 8]),
   (c.base+152,[]),
   (c.base+156,[])]

def stopEvents (c : Call) : List Observation :=
  [(c.base+124,[]),
   (c.base+128,[])]

def publishEvents (c : Call) : List Observation :=
  [(c.base+160,[.read (c.frame+64) 8]),
   (c.base+164,[.write (c.a.transfer) 8]),
   (c.base+168,[]),
   (c.base+172,[.write (c.a.transfer+16) 8]),
   (c.base+176,[]),
   (c.base+180,[.write (c.a.transfer+32) 8]),
   (c.base+184,[])]

def restoreEvents (c : Call) : List Observation :=
  [(c.base+188,[.read (c.frame) 8,.read (c.frame+8) 8]),
   (c.base+192,[])]

def drawEvents (c : Call) :=
  compareEvents c ++ (if (pool c.a.q).length < c.a.q.degree then lowerEvents c else []) ++
  resumeEvents c

def walkEvents (c : Call) (n : Nat) := (List.range n).flatMap (visitEvents c)

end Libp2p.FanoutList.ARM64
