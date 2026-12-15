import Models.IdxDelX86_64Contract

namespace Libp2p.IdxDel.X86_64
open X86
open TopicGet.Scan.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)


def startTrace (b key : Word) : List Observation :=
  [⟨b,3,some (key,8),none⟩, ⟨b+3,4,some (key+8,8),none⟩]

def initTrace (b key ptr : Word) : List Observation :=
  [⟨b+7,5,some (key+16,8),none⟩, ⟨b+12,3,none,none⟩, ⟨b+15,3,some (ptr,8),none⟩, ⟨b+18,4,none,none⟩, ⟨b+22,10,none,none⟩]

def byteTrace (b ptr : Word) : List Observation :=
  [⟨b+32,3,none,none⟩, ⟨b+35,2,none,none⟩, ⟨b+37,4,some (ptr,1),none⟩, ⟨b+41,3,none,none⟩, ⟨b+44,10,none,none⟩, ⟨b+54,4,none,none⟩, ⟨b+58,3,none,none⟩, ⟨b+61,3,none,none⟩, ⟨b+64,2,none,none⟩]

def reduceTrace (b : Word) : List Observation :=
  [⟨b+32,3,none,none⟩, ⟨b+35,2,none,none⟩, ⟨b+66,3,none,none⟩, ⟨b+69,6,none,none⟩]

def roundTrace (b key : Word) : List Observation :=
  [⟨b+75,3,none,none⟩, ⟨b+78,4,none,none⟩, ⟨b+82,3,none,none⟩, ⟨b+85,4,none,none⟩, ⟨b+89,3,none,none⟩, ⟨b+92,3,some (key,8),none⟩, ⟨b+95,4,none,none⟩, ⟨b+99,3,none,none⟩, ⟨b+102,2,none,none⟩]

def foundHomeTrace (b key : Word) : List Observation :=
  [⟨b+104,3,some (key,8),none⟩, ⟨b+107,2,none,none⟩, ⟨b+109,3,none,none⟩]

def probeTrace (b cur : Word) : List Observation :=
  [⟨b+112,4,some (cur,4),none⟩, ⟨b+116,3,none,none⟩, ⟨b+119,2,none,none⟩]

def occupiedTrace (b key : Word) : List Observation :=
  [⟨b+121,3,none,none⟩, ⟨b+124,3,some (key,8),none⟩, ⟨b+127,2,none,none⟩]

def matchTrace (b key : Word) : List Observation :=
  [⟨b+129,4,some (key+8,8),none⟩, ⟨b+133,2,none,none⟩]

def beginTrace (b : Word) : List Observation :=
  [⟨b+135,3,none,none⟩]

def advanceTrace (b key : Word) : List Observation :=
  [⟨b+138,3,none,none⟩, ⟨b+141,3,some (key,8),none⟩, ⟨b+144,2,none,none⟩]

def wrapTrace (b : Word) : List Observation :=
  [⟨b+146,2,none,none⟩, ⟨b+148,2,none,none⟩]

def checkTrace (b key : Word) : List Observation :=
  [⟨b+104,3,some (key,8),none⟩, ⟨b+107,2,none,none⟩]

def sideTrace (b : Word) : List Observation :=
  [⟨b+150,3,none,none⟩, ⟨b+153,2,none,none⟩]

def lowTrace (b : Word) : List Observation :=
  [⟨b+155,3,none,none⟩, ⟨b+158,2,none,none⟩]

def highTrace (b : Word) : List Observation :=
  [⟨b+160,3,none,none⟩, ⟨b+163,2,none,none⟩]

def stayTrace (b : Word) : List Observation :=
  [⟨b+165,2,none,none⟩]

def wrapLowTrace (b : Word) : List Observation :=
  [⟨b+167,3,none,none⟩, ⟨b+170,2,none,none⟩]

def wrapHighTrace (b : Word) : List Observation :=
  [⟨b+172,3,none,none⟩, ⟨b+175,2,none,none⟩]

def moveTrace (b cur dst : Word) : List Observation :=
  [⟨b+177,3,some (cur,4),none⟩, ⟨b+180,4,none,some (dst,4)⟩, ⟨b+184,3,none,none⟩, ⟨b+187,2,none,none⟩]

def endTrace (b key : Word) : List Observation :=
  [⟨b+189,3,some (key,8),none⟩, ⟨b+192,2,none,none⟩]

def clearTrace (b dst : Word) : List Observation :=
  [⟨b+194,8,none,some (dst,4)⟩]

def finishTrace (b sp : Word) : List Observation :=
  [⟨b+202,2,none,none⟩, ⟨b+204,1,some (sp,8),none⟩]

def hashBytes (b ptr : Word) : Nat → List Observation
  | 0 => reduceTrace b
  | j+1 => byteTrace b ptr ++ hashBytes b (ptr+1) j

def rounds (b key : Word) : Nat → List Observation
  | 0 => []
  | j+1 => roundTrace b key ++ rounds b key j

def hashTrace (b key ptr : Word) (e : Entry) :=
  initTrace b key ptr ++ hashBytes b (ptr+8) e.length ++ rounds b key 64

def nextTrace (b key : Word) (q : Request) (i : Nat) :=
  advanceTrace b key ++ if pos q i+1 < q.slots then [] else wrapTrace b

def decideTrace (b : Word) (h j origin : Nat) :=
  sideTrace b ++ if h ≤ j then lowTrace b ++
      (if origin ≤ h then [] else highTrace b ++ (if j < origin then [] else stayTrace b))
    else wrapLowTrace b ++ (if h < origin then [] else wrapHighTrace b)

def repairTrace (b index key table : Word) (q : Request) (i hole : Nat) : List Entry → List Observation
  | [] => probeTrace b (cell index (pos q i)) ++ endTrace b key ++ clearTrace b (cell index hole)
  | e :: es =>
    probeTrace b (cell index (pos q i)) ++ occupiedTrace b key ++ hashTrace b key (row table q e) e ++ checkTrace b key ++
    decideTrace b hole (pos q i) (home q e) ++
    if crosses q.slots hole (pos q i) (home q e) then
      moveTrace b (cell index (pos q i)) (cell index hole) ++ nextTrace b key q i ++ repairTrace b index key table q (i+1) (pos q i) es
    else nextTrace b key q i ++ repairTrace b index key table q (i+1) hole es

def eraseTrace (b index key table : Word) (q : Request) (i : Nat) : List Entry → List Observation
  | [] => probeTrace b (cell index (pos q i)) ++ endTrace b key
  | e :: es =>
    probeTrace b (cell index (pos q i)) ++ occupiedTrace b key ++ matchTrace b key ++
    if e.index = q.target.index then
      beginTrace b ++ nextTrace b key q i ++ repairTrace b index key table q (i+1) (pos q i) es
    else nextTrace b key q i ++ eraseTrace b index key table q (i+1) es

def publicTrace (b index key table sp : Word) (q : Request) :=
  startTrace b key ++ hashTrace b key (row table q q.target) q.target ++ foundHomeTrace b key ++
    eraseTrace b index key table q 0 q.entries ++ finishTrace b sp

def events (b : Word) (s : Cpu) (q : Request) := publicTrace b s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) := Segment r b s (events b s q) t

end Libp2p.IdxDel.X86_64
