import Models.OnUnsubscribeARM64Entry

namespace Libp2p.OnUnsubscribe.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def leadEvents (c : Call) : List Observation :=
  [(c.base,[.write (c.frame) 8,.write (c.frame+8) 8]),
   (c.base+4,[]),
   (c.base+8,[.write (c.frame+16) 8]),
   (c.base+12,[.write (c.frame+112) 8])]

def startEvents (c : Call) : List Observation :=
  [(c.base+16,[.read (c.a.input+16) 8]),
   (c.base+20,[]),
   (c.base+24,[.read (c.a.state+1352) 8]),
   (c.base+28,[.read (c.a.state+1344) 8]),
   (c.base+32,[]),
   (c.base+36,[])]

def doneEvents (c : Call) : List Observation :=
  [(c.base+40,[])]

def usedEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+44,[.read (c.a.topic i) 8]),
   (c.base+48,[])]

def sizeEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+52,[.read (c.a.topic i+16) 8]),
   (c.base+56,[]),
   (c.base+60,[])]

def matchStartEvents (c : Call) : List Observation :=
  [(c.base+64,[]),
   (c.base+68,[])]

def matchedEvents (c : Call) : List Observation :=
  [(c.base+72,[]),
   (c.base+76,[])]

def letterEvents (c : Call) (i j : Nat) : List Observation :=
  [(c.base+80,[.read (c.a.cursor j) 1]),
   (c.base+84,[.read (c.a.topic i+32+word j) 1]),
   (c.base+88,[]),
   (c.base+92,[])]

def sameEvents (c : Call) : List Observation :=
  [(c.base+96,[]),
   (c.base+100,[])]

def skipEvents (c : Call) : List Observation :=
  [(c.base+104,[]),
   (c.base+108,[]),
   (c.base+112,[]),
   (c.base+116,[])]

def selectEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+120,[.read (c.a.topic i+8) 8]),
   (c.base+124,[]),
   (c.base+128,[])]

def flagEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+132,[]),
   (c.base+136,[]),
   (c.base+140,[.write (c.a.topic i+8) 8])]

def prepareEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+132,[]),
   (c.base+136,[]),
   (c.base+140,[.write (c.a.topic i+8) 8]),
   (c.base+144,[.write (c.frame+24) 8]),
   (c.base+148,[.write (c.frame+88) 8]),
   (c.base+152,[.read (c.frame+16) 8]),
   (c.base+156,[]),
   (c.base+160,[.write (c.frame+72) 8]),
   (c.base+164,[.read (c.a.state+1328) 8]),
   (c.base+168,[.write (c.frame+56) 8]),
   (c.base+172,[.read (c.a.state+1336) 8]),
   (c.base+176,[.write (c.frame+64) 8]),
   (c.base+180,[.read (c.a.state+1352) 8]),
   (c.base+184,[]),
   (c.base+188,[.write (c.frame+40) 8]),
   (c.base+192,[.read (c.a.state+1360) 8]),
   (c.base+196,[]),
   (c.base+200,[]),
   (c.base+204,[]),
   (c.base+208,[.read (c.frame+112) 8]),
   (c.base+212,[.read (c.a.now) 8]),
   (c.base+216,[.write (c.frame+96) 8]),
   (c.base+220,[.read (c.a.state+840) 8]),
   (c.base+224,[.write (c.frame+104) 8]),
   (c.base+228,[])]

def moreEvents (c : Call) : List Observation :=
  [(c.base+232,[])]

def memberEvents (c : Call) (i j : Nat) : List Observation :=
  [(c.base+236,[.read (c.a.cell i j) 8]),
   (c.base+240,[]),
   (c.base+244,[])]

def pruneEvents (c : Call) : List Observation :=
  [(c.base+248,[.write (c.frame+32) 8]),
   (c.base+252,[.write (c.frame+48) 8]),
   (c.base+256,[.write (c.frame+80) 8]),
   (c.base+260,[.read (c.frame+16) 8]),
   (c.base+264,[]),
   (c.base+268,[])]

def leaveEvents (c : Call) : List Observation :=
  [(c.base+272,[.read (c.frame+32) 8]),
   (c.base+276,[.read (c.frame+24) 8]),
   (c.base+280,[]),
   (c.base+284,[.read (c.frame+16) 8]),
   (c.base+288,[]),
   (c.base+292,[])]

def recoverEvents (c : Call) : List Observation :=
  [(c.base+296,[.read (c.frame+32) 8]),
   (c.base+300,[.read (c.frame+48) 8]),
   (c.base+304,[.read (c.frame+80) 8])]

def nextEvents (c : Call) : List Observation :=
  [(c.base+308,[.read (c.frame+40) 8]),
   (c.base+312,[]),
   (c.base+316,[]),
   (c.base+320,[]),
   (c.base+324,[])]

def sendEvents (c : Call) : List Observation :=
  [(c.base+328,[.write (c.frame+80) 8]),
   (c.base+332,[.write (c.frame+88) 8]),
   (c.base+336,[.write (c.frame+96) 8]),
   (c.base+340,[.read (c.frame+16) 8]),
   (c.base+344,[]),
   (c.base+348,[])]

def tidyEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+352,[.read (c.frame+24) 8]),
   (c.base+356,[.read (c.a.topic i+8) 8]),
   (c.base+360,[.read (c.a.topic i+312) 8]),
   (c.base+364,[]),
   (c.base+368,[.read (c.a.topic i+288) 8]),
   (c.base+372,[]),
   (c.base+376,[.read (c.a.topic i+296) 8]),
   (c.base+380,[]),
   (c.base+384,[])]

def clearEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+388,[.write (c.a.topic i) 8])]

def restoreEvents (c : Call) : List Observation :=
  [(c.base+392,[]),
   (c.base+396,[.read (c.frame) 8,.read (c.frame+8) 8]),
   (c.base+400,[])]

def compareEvents (c : Call) (i : Nat) : Nat → Nat → List Observation
  | 0, _ => matchedEvents c
  | left+1, j => matchedEvents c ++ letterEvents c i j ++
      (if inputByte c.a.q j = rowByte c.a.q i j then
        sameEvents c ++ compareEvents c i left (j+1) else [])

def rowEvents (c : Call) (i : Nat) :=
  doneEvents c ++ usedEvents c i ++
  (if (c.a.q.topic i).used = 0 then [] else
    sizeEvents c i ++
    if (c.a.q.topic i).name.length = c.a.q.name.length then
      matchStartEvents c ++ compareEvents c i c.a.q.name.length 0
    else [])

def walkEvents (c : Call) : Nat → Nat → List Observation
  | 0, _ => doneEvents c
  | left+1, i => rowEvents c i ++
      if hit c.a.q i then [] else skipEvents c ++ walkEvents c left (i+1)

def lookupEvents (c : Call) := startEvents c ++ walkEvents c c.a.q.count 0

end Libp2p.OnUnsubscribe.ARM64
