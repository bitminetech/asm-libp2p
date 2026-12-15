import Models.IdxDelARM64Contract

namespace Libp2p.IdxDel.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)


def startTrace (b key : Word) : List Observation :=
  [(b,[.read (key) 8]), (b+4,[.read (key+8) 8]), (b+8,[.read (key+16) 8]), (b+12,[]), (b+16,[])]

def initTrace (b ptr : Word) : List Observation :=
  [(b+20,[]), (b+24,[.read (ptr) 8]), (b+28,[]), (b+32,[]), (b+36,[]), (b+40,[]), (b+44,[]), (b+48,[]), (b+52,[])]

def byteTrace (b ptr : Word) : List Observation :=
  [(b+56,[]), (b+60,[.read (ptr) 1]), (b+64,[]), (b+68,[]), (b+72,[]), (b+76,[]), (b+80,[])]

def reduceTrace (b : Word) : List Observation :=
  [(b+56,[]), (b+84,[]), (b+88,[])]

def roundTrace (b : Word) : List Observation :=
  [(b+92,[]), (b+96,[]), (b+100,[]), (b+104,[]), (b+108,[]), (b+112,[]), (b+116,[])]

def foundHomeTrace (b : Word) : List Observation :=
  [(b+120,[]), (b+124,[]), (b+128,[])]

def probeTrace (b cur : Word) : List Observation :=
  [(b+132,[.read (cur) 4]), (b+136,[])]

def occupiedTrace (b : Word) : List Observation :=
  [(b+140,[]), (b+144,[]), (b+148,[])]

def matchTrace (b : Word) : List Observation :=
  [(b+152,[]), (b+156,[])]

def beginTrace (b : Word) : List Observation :=
  [(b+160,[])]

def advanceTrace (b : Word) : List Observation :=
  [(b+164,[]), (b+168,[]), (b+172,[]), (b+176,[])]

def wrapTrace (_b : Word) : List Observation :=
  []

def checkTrace (b : Word) : List Observation :=
  [(b+120,[]), (b+124,[])]

def sideTrace (b : Word) : List Observation :=
  [(b+180,[]), (b+184,[])]

def lowTrace (b : Word) : List Observation :=
  [(b+188,[]), (b+192,[])]

def highTrace (b : Word) : List Observation :=
  [(b+196,[]), (b+200,[])]

def stayTrace (b : Word) : List Observation :=
  [(b+204,[])]

def wrapLowTrace (b : Word) : List Observation :=
  [(b+208,[]), (b+212,[])]

def wrapHighTrace (b : Word) : List Observation :=
  [(b+216,[]), (b+220,[])]

def moveTrace (b dst : Word) : List Observation :=
  [(b+224,[]), (b+228,[.write (dst) 4]), (b+232,[]), (b+236,[])]

def endTrace (b : Word) : List Observation :=
  [(b+240,[]), (b+244,[])]

def clearTrace (b dst : Word) : List Observation :=
  [(b+248,[.write (dst) 4])]

def finishTrace (b : Word) : List Observation :=
  [(b+252,[]), (b+256,[])]

def hashBytes (b ptr : Word) : Nat → List Observation
  | 0 => reduceTrace b
  | j+1 => byteTrace b ptr ++ hashBytes b (ptr+1) j

def rounds (b key : Word) : Nat → List Observation
  | 0 => []
  | j+1 => roundTrace b ++ rounds b key j

def hashTrace (b key ptr : Word) (e : Entry) :=
  initTrace b ptr ++ hashBytes b (ptr+8) e.length ++ rounds b key 64

def nextTrace (b _key : Word) (q : Request) (i : Nat) :=
  advanceTrace b ++ if pos q i+1 < q.slots then [] else wrapTrace b

def decideTrace (b : Word) (h j origin : Nat) :=
  sideTrace b ++ if h ≤ j then lowTrace b ++
      (if origin ≤ h then [] else highTrace b ++ (if j < origin then [] else stayTrace b))
    else wrapLowTrace b ++ (if h < origin then [] else wrapHighTrace b)

def repairTrace (b index key table : Word) (q : Request) (i hole : Nat) : List Entry → List Observation
  | [] => probeTrace b (cell index (pos q i)) ++ endTrace b ++ clearTrace b (cell index hole)
  | e :: es =>
    probeTrace b (cell index (pos q i)) ++ occupiedTrace b ++ hashTrace b key (row table q e) e ++ checkTrace b ++
    decideTrace b hole (pos q i) (home q e) ++
    if crosses q.slots hole (pos q i) (home q e) then
      moveTrace b (cell index hole) ++ nextTrace b key q i ++ repairTrace b index key table q (i+1) (pos q i) es
    else nextTrace b key q i ++ repairTrace b index key table q (i+1) hole es

def eraseTrace (b index key table : Word) (q : Request) (i : Nat) : List Entry → List Observation
  | [] => probeTrace b (cell index (pos q i)) ++ endTrace b
  | e :: es =>
    probeTrace b (cell index (pos q i)) ++ occupiedTrace b ++ matchTrace b ++
    if e.index = q.target.index then
      beginTrace b ++ nextTrace b key q i ++ repairTrace b index key table q (i+1) (pos q i) es
    else nextTrace b key q i ++ eraseTrace b index key table q (i+1) es

def publicTrace (b index key table _sp : Word) (q : Request) :=
  startTrace b key ++ hashTrace b key (row table q q.target) q.target ++ foundHomeTrace b ++
    eraseTrace b index key table q 0 q.entries ++ finishTrace b

def events (b : Word) (s : State) (q : Request) := publicTrace b (ptr s) (arg s) (input s) 0 q

def Run (b : Word) (s t : State) (q : Request) := Segment b s (events b s q) t

end Libp2p.IdxDel.ARM64
