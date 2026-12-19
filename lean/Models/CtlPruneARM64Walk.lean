import Models.CtlPruneBytes
import Models.CtlPruneARM64Loop

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

def limitEvents (c : Call) : List Observation :=
  [(c.base+228,[.read (c.frame+64) 8]),
   (c.base+232,[]),
   (c.base+236,[])]

def startEvents (c : Call) : List Observation :=
  [(c.base+240,[.read (c.frame+56) 8]),
   (c.base+244,[.read (c.frame+16) 8]),
   (c.base+248,[.read (c.a.request+16) 8]),
   (c.base+252,[.read (c.frame+24) 8]),
   (c.base+256,[.read (c.frame+32) 8])]

def doneEvents (c : Call) : List Observation :=
  [(c.base+260,[])]

def usedEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+264,[.read (c.a.topic i) 8]),
   (c.base+268,[])]

def sizeEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+272,[.read (c.a.topic i+16) 8]),
   (c.base+276,[]),
   (c.base+280,[])]

def matchStartEvents (c : Call) : List Observation :=
  [(c.base+284,[]),
   (c.base+288,[])]

def matchedEvents (c : Call) : List Observation :=
  [(c.base+292,[]),
   (c.base+296,[])]

def letterEvents (c : Call) (i j : Nat) : List Observation :=
  [(c.base+300,[.read (c.a.cursor (fields c.a.q).start + word j) 1]),
   (c.base+304,[.read (c.a.topic i+32+word j) 1]),
   (c.base+308,[]),
   (c.base+312,[])]

def sameEvents (c : Call) : List Observation :=
  [(c.base+316,[]),
   (c.base+320,[])]

def skipEvents (c : Call) : List Observation :=
  [(c.base+324,[]),
   (c.base+328,[]),
   (c.base+332,[]),
   (c.base+336,[])]

def selectEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+340,[.write (c.frame+32) 8]),
   (c.base+344,[.read (c.a.cell i) 8]),
   (c.base+348,[]),
   (c.base+352,[])]

def removeEvents (c : Call) : List Observation :=
  [(c.base+356,[.read (c.frame+16) 8]),
   (c.base+360,[]),
   (c.base+364,[]),
   (c.base+368,[])]

def timeoutEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+372,[.read (c.frame+32) 8]),
   (c.base+376,[.read (c.frame+16) 8]),
   (c.base+380,[.read (c.a.request+32) 8]),
   (c.base+384,[.read (c.frame+72) 8]),
   (c.base+388,[]),
   (c.base+392,[.read (c.a.cell i+16) 8]),
   (c.base+396,[]),
   (c.base+400,[])]

def extendEvents (c : Call) (i : Nat) : List Observation :=
  [(c.base+404,[.write (c.a.cell i+16) 8])]

def restoreEvents (c : Call) : List Observation :=
  [(c.base+408,[]),
   (c.base+412,[.read (c.frame) 8,.read (c.frame+8) 8]),
   (c.base+416,[])]


def compareEvents (c : Call) (i : Nat) : Nat → Nat → List Observation
  | 0, _ => matchedEvents c
  | left+1, j => matchedEvents c ++ letterEvents c i j ++
      (if inputByte c.a.q j = rowByte c.a.q i j then
        sameEvents c ++ compareEvents c i left (j+1) else [])

def rowEvents (c : Call) (i : Nat) :=
  doneEvents c ++ usedEvents c i ++
  (if (c.a.q.row i).mesh.departure.used = 0 then [] else
    sizeEvents c i ++
    if (c.a.q.row i).name.length = (fields c.a.q).size.toNat then
      matchStartEvents c ++ compareEvents c i (fields c.a.q).size.toNat 0
    else [])

def walkEvents (c : Call) : Nat → Nat → List Observation
  | 0, _ => doneEvents c
  | left+1, i => rowEvents c i ++
      if hit c.a.q i then [] else skipEvents c ++ walkEvents c left (i+1)

def lookupEvents (c : Call) := limitEvents c ++
  if usable c.a.q then startEvents c ++ walkEvents c c.a.q.count 0 else []

end Libp2p.CtlPrune.ARM64
