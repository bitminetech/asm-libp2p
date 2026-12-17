import Models.CtlIdontwantARM64Contract
namespace Libp2p.CtlIdontwant.ARM64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)

set_option maxRecDepth 20000

def mark (b io src dst : Word) (i : Fin 130) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.read (io+16) 8]
    | 3 => [.read (io+56) 8]
    | 4 => [.read (io+24) 8]
    | 8 => [.write (io+56) 8]
    | 9 => [.read (io+32) 8]
    | 12 => [.read (io) 8]
    | 14 => [.read (io+8) 8]
    | 96 => [.read (io+32) 8]
    | 98 => [.write (io+32) 8]
    | 102 => [.read (io+48) 8]
    | 106 => [.read (io+16) 8]
    | 110 => [.write (io+48) 8]
    | 111 => [.read (io+40) 8]
    | 112 => [.write (dst) 8]
    | 113 => [.write (dst+8) 8]
    | 115 => [.read (src) 1]
    | 116 => [.write (dst) 1]
    | 122 => [.read (io+32) 8]
    | 125 => [.read (io+8) 8]
    | _ => []
  (b+word (4*i.val),data)

def noSlotPath : List (Fin 130) := [0,1,2]
def fullPath : List (Fin 130) := [0,1,2,3,4,5,6]
def countedPath : List (Fin 130) := [0,1,2,3,4,5,6,7,8]
def checkPath : List (Fin 130) := [9,10,11]
def initPath : List (Fin 130) := [12,13,14,15,16]
def absentPath : List (Fin 130) := [92,93]
def pickPath : List (Fin 130) := [94,95]
def spendPath : List (Fin 130) := [96,97,98]
def sizePath : List (Fin 130) := [99,100,101]
def choosePath : List (Fin 130) := [102,103,104,105,106,107,108]
def wrapPath : List (Fin 130) := [109]
def movePath : List (Fin 130) := [110]
def stampPath : List (Fin 130) := [111,112,113,114]
def copyPath : List (Fin 130) := [115,116,117,118,119,120,121]
def testPath : List (Fin 130) := [122,123,124]
def reloadPath : List (Fin 130) := [125,126,127,19,20]
def exitPath : List (Fin 130) := [128,129]

def phase (b : Word) (s : State) (q : Request) (xs : List (Fin 130)) (src dst : Word := 0) :=
  xs.map (mark b (arg s) ((source q (ptr s))+src) dst)

def openTrace (b : Word) (s : State) (q : Request) :=
  if q.slots = 0 then phase b s q noSlotPath
  else if q.count < q.maxMessages then
    phase b s q countedPath ++ phase b s q checkPath ++ (if q.budget = 0 then [] else phase b s q initPath)
  else phase b s q fullPath

def copyTrace (b : Word) (s : State) (q : Request) : Nat → Word → Word → List Observation
  | 0,_,_ => []
  | n+1,x,y => phase b s q copyPath x y ++ copyTrace b s q n (x+1) (y+1)

def insertTrace (b : Word) (s : State) (q : Request) (o : Response) (head : Word) :=
  let dst := entry (ring s) head
  phase b s q choosePath ++ (if head+1 = q.slots then phase b s q wrapPath else []) ++
  phase b s q movePath ++ phase b s q stampPath 0 dst ++
  copyTrace b s q o.length.toNat o.value (dst+16)

def decisionTrace (b : Word) (s : State) (q : Request) : Decision → List Observation
  | .absent => phase b s q absentPath
  | .skip => phase b s q absentPath ++ phase b s q pickPath ++ phase b s q reloadPath
  | .take o head stop =>
    phase b s q absentPath ++ phase b s q pickPath ++ phase b s q spendPath ++ phase b s q sizePath ++
    (if usable o then insertTrace b s q o head else []) ++ phase b s q testPath ++
    (if stop then [] else phase b s q reloadPath)

def roundTrace (b : Word) (s : State) (q : Request) (r : Round) :=
  r.labels.flatMap (blockTrace b s q) ++ decisionTrace b s q r.decision

def events (b : Word) (s : State) (q : Request) (xs : List Round) :=
  openTrace b s q ++ xs.flatMap (roundTrace b s q) ++ phase b s q exitPath

end Libp2p.CtlIdontwant.ARM64
