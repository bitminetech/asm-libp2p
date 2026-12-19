import Models.FanoutMaintainARM64Entry

namespace Libp2p.FanoutMaintain.ARM64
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
   (c.base+24,[.read (c.a.transfer+48) 8]),
   (c.base+28,[.write (c.frame+64) 8,.write (c.frame+72) 8]),
   (c.base+32,[.read (c.a.transfer+40) 8]),
   (c.base+36,[.read (c.a.topic+304) 8]),
   (c.base+40,[]),
   (c.base+44,[.read (c.a.transfer+56) 8]),
   (c.base+48,[]),
   (c.base+52,[])]

def expireEvents (c : Call) : List Observation :=
  [(c.base+56,[.write (c.a.transfer) 8]),
   (c.base+60,[.write (c.frame+72) 8]),
   (c.base+64,[.read (c.a.topic+8) 8]),
   (c.base+68,[.read (c.a.topic+312) 8]),
   (c.base+72,[]),
   (c.base+76,[.read (c.a.topic+288) 8]),
   (c.base+80,[]),
   (c.base+84,[])]

def releaseEvents (c : Call) : List Observation :=
  [(c.base+88,[.write (c.a.topic) 8]),
   (c.base+92,[])]

def intakeEvents (c : Call) : List Observation :=
  [(c.base+96,[])]

def resetEvents (c : Call) : List Observation :=
  [(c.base+100,[.read (c.frame+16) 8,.read (c.frame+24) 8]),
   (c.base+104,[.read (c.frame+32) 8,.read (c.frame+40) 8]),
   (c.base+108,[.read (c.frame+48) 8]),
   (c.base+112,[.read (c.a.transfer) 8]),
   (c.base+116,[.write (c.a.topic+296) 8]),
   (c.base+120,[.read (c.a.transfer+8) 8]),
   (c.base+124,[.read (c.frame+64) 8]),
   (c.base+128,[])]

def clearEvents (c : Call) (j : Nat) : List Observation :=
  [(c.base+132,[]),
   (c.base+136,[.read (c.a.flags j) 8]),
   (c.base+140,[]),
   (c.base+144,[.write (c.a.flags j) 8]),
   (c.base+148,[]),
   (c.base+152,[]),
   (c.base+156,[])]

def clearedEvents (c : Call) : List Observation :=
  [(c.base+132,[])]

def rewindEvents (c : Call) : List Observation :=
  [(c.base+160,[])]

def keepEvents (c : Call) (j : Nat) : List Observation :=
  [(c.base+164,[]),
   (c.base+168,[]),
   (c.base+172,[.read (c.a.item j) 4]),
   (c.base+176,[]),
   (c.base+180,[.read (c.a.flags (((retained c.a.q)[j]?.getD 0)).toNat) 8]),
   (c.base+184,[]),
   (c.base+188,[.write (c.a.flags (((retained c.a.q)[j]?.getD 0)).toNat) 8]),
   (c.base+192,[]),
   (c.base+196,[])]

def keptEvents (c : Call) : List Observation :=
  [(c.base+164,[]),
   (c.base+168,[])]

def capacityEvents (c : Call) : List Observation :=
  [(c.base+200,[.read (c.frame+72) 8]),
   (c.base+204,[]),
   (c.base+208,[])]

def chooseEvents (c : Call) : List Observation :=
  [(c.base+212,[]),
   (c.base+216,[.write (c.frame+72) 8]),
   (c.base+220,[.read (c.frame+64) 8]),
   (c.base+224,[.write (c.a.transfer) 8]),
   (c.base+228,[]),
   (c.base+232,[.write (c.a.transfer+16) 8,.write (c.a.transfer+24) 8]),
   (c.base+236,[])]

def setupEvents (c : Call) : List Observation :=
  [(c.base+240,[.read (c.frame+32) 8,.read (c.frame+40) 8]),
   (c.base+244,[.read (c.a.transfer) 8]),
   (c.base+248,[.write (c.frame+80) 8,.write (c.frame+88) 8]),
   (c.base+252,[]),
   (c.base+256,[.read (c.frame+56) 8]),
   (c.base+260,[])]

def compareEvents (c : Call) : List Observation :=
  [(c.base+264,[.read (c.frame+16) 8,.read (c.frame+24) 8]),
   (c.base+268,[.read (c.frame+32) 8,.read (c.frame+40) 8]),
   (c.base+272,[.read (c.frame+48) 8]),
   (c.base+276,[.read (c.frame+72) 8]),
   (c.base+280,[.read (c.frame+88) 8]),
   (c.base+284,[]),
   (c.base+288,[])]

def lowerEvents (c : Call) : List Observation :=
  [(c.base+292,[])]

def resumeEvents (c : Call) : List Observation :=
  [(c.base+296,[.read (c.a.topic+296) 8]),
   (c.base+300,[]),
   (c.base+304,[.write (c.a.topic+296) 8]),
   (c.base+308,[.read (c.a.transfer+8) 8]),
   (c.base+312,[])]

def visitEvents (c : Call) (j : Nat) : List Observation :=
  [(c.base+316,[]),
   (c.base+320,[]),
   (c.base+324,[.read (c.a.item j) 4]),
   (c.base+328,[]),
   (c.base+332,[.read (c.a.flags (permuted c.a.q j).toNat) 8]),
   (c.base+336,[]),
   (c.base+340,[.write (c.a.flags (permuted c.a.q j).toNat) 8]),
   (c.base+344,[]),
   (c.base+348,[])]

def stopEvents (c : Call) : List Observation :=
  [(c.base+316,[]),
   (c.base+320,[])]

def restoreEvents (c : Call) : List Observation :=
  [(c.base+352,[]),
   (c.base+356,[.read (c.frame) 8,.read (c.frame+8) 8]),
   (c.base+360,[])]

def drawEvents (c : Call) :=
  compareEvents c ++ (if (pool c.a.q).length < deficit c.a.q then lowerEvents c else []) ++
  resumeEvents c

def walkEvents (c : Call) (n : Nat) := (List.range n).flatMap (visitEvents c)

end Libp2p.FanoutMaintain.ARM64
