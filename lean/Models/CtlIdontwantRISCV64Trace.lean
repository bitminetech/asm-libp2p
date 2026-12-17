import Models.CtlIdontwantRISCV64Contract
noncomputable section
namespace Libp2p.CtlIdontwant.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 20000

def mark (b io src dst : Word) (i : Fin 120) : Observation :=
  let data := match i.val with
    | 0 => some (io+16,8)
    | 2 => some (io+56,8)
    | 3 => some (io+24,8)
    | 6 => some (io+56,8)
    | 7 => some (io+32,8)
    | 9 => some (io,8)
    | 11 => some (io+8,8)
    | 87 => some (io+32,8)
    | 89 => some (io+32,8)
    | 93 => some (io+48,8)
    | 98 => some (io+16,8)
    | 101 => some (io+48,8)
    | 102 => some (io+40,8)
    | 103 => some (dst,8)
    | 104 => some (dst+8,8)
    | 107 => some (src,1)
    | 108 => some (dst,1)
    | 113 => some (io+32,8)
    | 115 => some (io+8,8)
    | _ => none
  event b i data

def noSlotPath : List (Fin 120) := [0,1]
def fullPath : List (Fin 120) := [0,1,2,3,4]
def countedPath : List (Fin 120) := [0,1,2,3,4,5,6]
def checkPath : List (Fin 120) := [7,8]
def initPath : List (Fin 120) := [9,10,11,12,13]
def absentPath : List (Fin 120) := [83,84]
def pickPath : List (Fin 120) := [85,86]
def spendPath : List (Fin 120) := [87,88,89]
def sizePath : List (Fin 120) := [90,91,92]
def choosePath : List (Fin 120) := [93,94,95,96,97,98,99]
def wrapPath : List (Fin 120) := [100]
def movePath : List (Fin 120) := [101]
def stampPath : List (Fin 120) := [102,103,104,105]
def copyPath : List (Fin 120) := [106,107,108,109,110,111,112]
def testPath : List (Fin 120) := [113,114]
def reloadPath : List (Fin 120) := [115,116,117,15,16]
def exitPath : List (Fin 120) := [118,119]

def phase (c : Call) (xs : List (Fin 120)) (src dst : Word := 0) :=
  xs.map (mark c.base c.actions ((source c.q c.request)+src) dst)

def openTrace (c : Call) :=
  if c.q.slots = 0 then phase c noSlotPath
  else if c.q.count < c.q.maxMessages then
    phase c countedPath ++ phase c checkPath ++ (if c.q.budget = 0 then [] else phase c initPath)
  else phase c fullPath

def copyTrace (c : Call) : Nat → Word → Word → List Observation
  | 0,_,_ => []
  | n+1,x,y => phase c copyPath x y ++ copyTrace c n (x+1) (y+1)

def insertTrace (c : Call) (o : Response) (head : Word) :=
  let dst := entry c.ring head
  phase c choosePath ++ (if head+1 = c.q.slots then phase c wrapPath else []) ++
  phase c movePath ++ phase c stampPath 0 dst ++
  copyTrace c o.length.toNat o.value (dst+16)

def decisionTrace (c : Call) : Decision → List Observation
  | .absent => phase c absentPath
  | .skip => phase c absentPath ++ phase c pickPath ++ phase c reloadPath
  | .take o head stop =>
    phase c absentPath ++ phase c pickPath ++ phase c spendPath ++ phase c sizePath ++
    (if usable o then insertTrace c o head else []) ++ phase c testPath ++
    (if stop then [] else phase c reloadPath)

def roundTrace (c : Call) (r : Round) :=
  r.labels.flatMap (blockTrace c) ++ decisionTrace c r.decision

def events (c : Call) (xs : List Round) :=
  openTrace c ++ xs.flatMap (roundTrace c) ++ phase c exitPath

end Libp2p.CtlIdontwant.RISCV64
