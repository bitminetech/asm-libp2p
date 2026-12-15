import Models.IdxDelRISCV64Contract

noncomputable section
namespace Libp2p.IdxDel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)
open VarintLength.RISCV64 (patchWord)

def startTrace (b key : Word) : List Observation :=
  [event b 0 (some (key,8)), event b 1 (some (key+8,8)), event b 2 (some (key+16,8)), event b 3, event b 4]

def initTrace (b ptr : Word) : List Observation :=
  [event b 5, event b 6, event b 7 (some (ptr,8)), event b 8, event b 9, event b 10, event b 11, event b 12, event b 13, event b 14, event b 15, event b 16, event b 17, event b 18, event b 19]

def byteTrace (b ptr : Word) : List Observation :=
  [event b 20, event b 21 (some (ptr,1)), event b 22, event b 23, event b 24, event b 25, event b 26]

def reduceTrace (b : Word) : List Observation :=
  [event b 20, event b 27, event b 28]

def roundTrace (b : Word) : List Observation :=
  [event b 29, event b 30, event b 31, event b 32, event b 33, event b 34, event b 35, event b 36, event b 37, event b 38]

def foundHomeTrace (b : Word) : List Observation :=
  [event b 39, event b 40]

def probeTrace (b cur : Word) : List Observation :=
  [event b 41, event b 42, event b 43 (some (cur,4)), event b 44]

def occupiedTrace (b : Word) : List Observation :=
  [event b 45, event b 46]

def matchTrace (b : Word) : List Observation :=
  [event b 47]

def beginTrace (b : Word) : List Observation :=
  [event b 48]

def advanceTrace (b : Word) : List Observation :=
  [event b 49, event b 50]

def wrapTrace (b : Word) : List Observation :=
  [event b 51, event b 52]

def checkTrace (b : Word) : List Observation :=
  [event b 39]

def sideTrace (b : Word) : List Observation :=
  [event b 53]

def lowTrace (b : Word) : List Observation :=
  [event b 54]

def highTrace (b : Word) : List Observation :=
  [event b 55]

def stayTrace (b : Word) : List Observation :=
  [event b 56]

def wrapLowTrace (b : Word) : List Observation :=
  [event b 57]

def wrapHighTrace (b : Word) : List Observation :=
  [event b 58]

def moveTrace (b dst : Word) : List Observation :=
  [event b 59, event b 60, event b 61, event b 62 (some (dst,4)), event b 63, event b 64]

def endTrace (b : Word) : List Observation :=
  [event b 65]

def clearTrace (b dst : Word) : List Observation :=
  [event b 66, event b 67, event b 68 (some (dst,4))]

def finishTrace (b : Word) : List Observation :=
  [event b 69, event b 70]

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

def events (c : Call) := publicTrace c.base c.state c.key c.table 0 c.q

def Run (c : Call) (s t : Machine) := Segment c.base c.caller s (events c) t

end Libp2p.IdxDel.RISCV64
