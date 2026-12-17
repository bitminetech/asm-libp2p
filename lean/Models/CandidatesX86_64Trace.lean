import Requirements.Candidates
import Models.CandidatesX86_64Contract

namespace Libp2p.Candidates.X86_64
open X86
open VarintPut.X86_64 (Observation)

def startPath : List (Fin 86) := [0, 1]
def checkPath : List (Fin 86) := [2, 3, 4]
def statusPath : List (Fin 86) := [5, 6, 7]
def flagPath : List (Fin 86) := [8, 9, 10]
def streamPath : List (Fin 86) := [11, 12, 13]
def outboundPath : List (Fin 86) := [14, 15, 16]
def requirePath : List (Fin 86) := [17, 18]
def memberPath : List (Fin 86) := [19, 20, 21, 22, 23, 24, 25, 26]
def refusePath : List (Fin 86) := [27, 28, 29, 30, 31]
def backoffPath : List (Fin 86) := [32, 33]
def timePath : List (Fin 86) := [34, 35, 36, 37]
def scorePath : List (Fin 86) := [38]
def thresholdPath : List (Fin 86) := [56]
def cmpPath : List (Fin 86) := [74, 75]
def emitPath : List (Fin 86) := [76, 77]
def nextPath : List (Fin 86) := [78, 79, 80, 81, 82]
def finishPath : List (Fin 86) := [83, 84, 85]
def newPosPath : List (Fin 86) := [39, 40, 41, 49, 50, 51, 52, 53, 54]
def newNegPath : List (Fin 86) := [39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
def newPNaNPath : List (Fin 86) := [39, 40, 41, 49, 50, 51, 55]
def newNNaNPath : List (Fin 86) := [39, 40, 41, 42, 43, 44, 55]
def oldPosPath : List (Fin 86) := [57, 58, 59, 67, 68, 69, 70, 71, 72]
def oldNegPath : List (Fin 86) := [57, 58, 59, 60, 61, 62, 63, 64, 65, 66]
def oldPNaNPath : List (Fin 86) := [57, 58, 59, 67, 68, 69, 73]
def oldNNaNPath : List (Fin 86) := [57, 58, 59, 60, 61, 62, 73]

def newKey (x : Word) : List (Fin 86) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then newPNaNPath else newPosPath
  else if 0xfff0000000000000 < x then newNNaNPath else newNegPath

def oldKey (x : Word) : List (Fin 86) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then oldPNaNPath else oldPosPath
  else if 0xfff0000000000000 < x then oldNNaNPath else oldNegPath

def mark (b : Word) (s : Cpu) (q : Request) (i j : Nat) (k : Fin 86) : Observation :=
  let load := match k.val with
    | 2 => some (arg s,8)
    | 5 => some (peer (peers s) i + 4,4)
    | 8 => some (peer (peers s) i + 72,8)
    | 11 => some (peer (peers s) i + 80,8)
    | 14 => some (arg s + 16,8)
    | 19 => some (entry (column s) q i,8)
    | 20 => some (arg s + 16,8)
    | 27 => some (arg s + 24,8)
    | 34 => some (entry (column s) q i + 16,8)
    | 35 => some (arg s + 40,8)
    | 38 => some (peer (peers s) i + 160,8)
    | 56 => some (arg s + 32,8)
    | 80 => some (arg s + 8,8)
    | 85 => some (s.regs.rsp,8)
    | _ => none
  let store := match k.val with
    | 76 => some (cell (ptr s) j,4)
    | 83 => some (arg s,8)
    | _ => none
  ⟨b+word offsets[k.val]!,instructions[k.val]!.len,load,store⟩

def phase (b : Word) (s : Cpu) (q : Request) (i j : Nat) (is : List (Fin 86)) :=
  is.map (mark b s q i j)

end Libp2p.Candidates.X86_64
