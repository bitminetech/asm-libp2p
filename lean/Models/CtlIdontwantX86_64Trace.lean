import Models.CtlIdontwantX86_64Contract
namespace Libp2p.CtlIdontwant.X86_64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 20000

def mark (b io sp src dst : Word) (i : Fin 133) : Observation :=
  let read := match i.val with
    | 1 => some (io+16,8)
    | 4 => some (io+56,8)
    | 5 => some (io+24,8)
    | 10 => some (io+32,8)
    | 13 => some (io,8)
    | 15 => some (io+8,8)
    | 98 => some (io+32,8)
    | 105 => some (io+48,8)
    | 109 => some (io+16,8)
    | 114 => some (io+40,8)
    | 118 => some (src,1)
    | 125 => some (io+32,8)
    | 128 => some (io+8,8)
    | 132 => some (sp,8)
    | _ => none
  let write := match i.val with
    | 9 => some (io+56,8)
    | 100 => some (io+32,8)
    | 113 => some (io+48,8)
    | 115 => some (dst,8)
    | 116 => some (dst+8,8)
    | 119 => some (dst,1)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,read,write⟩

def noSlotPath : List (Fin 133) := [0,1,2,3]
def fullPath : List (Fin 133) := [0,1,2,3,4,5,6,7]
def countedPath : List (Fin 133) := [0,1,2,3,4,5,6,7,8,9]
def checkPath : List (Fin 133) := [10,11,12]
def initPath : List (Fin 133) := [13,14,15,16,17]
def absentPath : List (Fin 133) := [94,95]
def pickPath : List (Fin 133) := [96,97]
def spendPath : List (Fin 133) := [98,99,100]
def sizePath : List (Fin 133) := [101,102,103,104]
def choosePath : List (Fin 133) := [105,106,107,108,109,110,111]
def wrapPath : List (Fin 133) := [112]
def movePath : List (Fin 133) := [113]
def stampPath : List (Fin 133) := [114,115,116,117]
def copyPath : List (Fin 133) := [118,119,120,121,122,123,124]
def testPath : List (Fin 133) := [125,126,127]
def reloadPath : List (Fin 133) := [128,129,130,20,21]
def exitPath : List (Fin 133) := [131,132]

def phase (b : Word) (s : Cpu) (q : Request) (xs : List (Fin 133)) (src dst : Word := 0) :=
  xs.map (mark b (arg s) s.regs.rsp ((source q (ptr s))+src) dst)

def openTrace (b : Word) (s : Cpu) (q : Request) :=
  if q.slots = 0 then phase b s q noSlotPath
  else if q.count < q.maxMessages then
    phase b s q countedPath ++ phase b s q checkPath ++ (if q.budget = 0 then [] else phase b s q initPath)
  else phase b s q fullPath

def copyTrace (b : Word) (s : Cpu) (q : Request) : Nat → Word → Word → List Observation
  | 0,_,_ => []
  | n+1,x,y => phase b s q copyPath x y ++ copyTrace b s q n (x+1) (y+1)

def insertTrace (b : Word) (s : Cpu) (q : Request) (o : Response) (head : Word) :=
  let dst := entry (ring s) head
  phase b s q choosePath ++ (if head+1 = q.slots then phase b s q wrapPath else []) ++
  phase b s q movePath ++ phase b s q stampPath 0 dst ++
  copyTrace b s q o.length.toNat o.value (dst+16)

def decisionTrace (b : Word) (s : Cpu) (q : Request) : Decision → List Observation
  | .absent => phase b s q absentPath
  | .skip => phase b s q absentPath ++ phase b s q pickPath ++ phase b s q reloadPath
  | .take o head stop =>
    phase b s q absentPath ++ phase b s q pickPath ++ phase b s q spendPath ++ phase b s q sizePath ++
    (if usable o then insertTrace b s q o head else []) ++ phase b s q testPath ++
    (if stop then [] else phase b s q reloadPath)

def roundTrace (b : Word) (s : Cpu) (q : Request) (r : Round) :=
  r.labels.flatMap (blockTrace b s q) ++ decisionTrace b s q r.decision

def events (b : Word) (s : Cpu) (q : Request) (xs : List Round) :=
  openTrace b s q ++ xs.flatMap (roundTrace b s q) ++ phase b s q exitPath

end Libp2p.CtlIdontwant.X86_64
