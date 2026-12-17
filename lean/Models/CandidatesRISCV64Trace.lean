import Requirements.Candidates
import Models.CandidatesRISCV64Contract

noncomputable section
namespace Libp2p.Candidates.RISCV64

def startPath : List (Fin 80) := [0, 1]
def checkPath : List (Fin 80) := [2, 3]
def statusPath : List (Fin 80) := [4, 5, 6]
def flagPath : List (Fin 80) := [7, 8, 9]
def streamPath : List (Fin 80) := [10, 11, 12]
def outboundPath : List (Fin 80) := [13, 14, 15]
def requirePath : List (Fin 80) := [16, 17]
def memberPath : List (Fin 80) := [18, 19, 20, 21, 22, 23]
def refusePath : List (Fin 80) := [24, 25, 26, 27]
def backoffPath : List (Fin 80) := [28, 29]
def timePath : List (Fin 80) := [30, 31, 32]
def scorePath : List (Fin 80) := [33]
def thresholdPath : List (Fin 80) := [50]
def cmpPath : List (Fin 80) := [67]
def emitPath : List (Fin 80) := [68, 69, 70, 71]
def nextPath : List (Fin 80) := [72, 73, 74, 75, 76]
def finishPath : List (Fin 80) := [77, 78, 79]
def newPosPath : List (Fin 80) := [34, 35, 36, 42, 43, 44, 45, 46, 47, 48]
def newNegPath : List (Fin 80) := [34, 35, 36, 37, 38, 39, 40, 41]
def newPNaNPath : List (Fin 80) := [34, 35, 36, 42, 43, 44, 49]
def newNNaNPath : List (Fin 80) := [34, 35, 36, 37, 38, 39, 49]
def oldPosPath : List (Fin 80) := [51, 52, 53, 59, 60, 61, 62, 63, 64, 65]
def oldNegPath : List (Fin 80) := [51, 52, 53, 54, 55, 56, 57, 58]
def oldPNaNPath : List (Fin 80) := [51, 52, 53, 59, 60, 61, 66]
def oldNNaNPath : List (Fin 80) := [51, 52, 53, 54, 55, 56, 66]

def newKey (x : Word) : List (Fin 80) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then newPNaNPath else newPosPath
  else if 0xfff0000000000000 < x then newNNaNPath else newNegPath

def oldKey (x : Word) : List (Fin 80) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then oldPNaNPath else oldPosPath
  else if 0xfff0000000000000 < x then oldNNaNPath else oldNegPath

def mark (c : Call) (i j : Nat) (k : Fin 80) : Observation :=
  let data := match k.val with
    | 2 => some (c.count,8)
    | 4 => some (peer c.table i + 4,4)
    | 7 => some (peer c.table i + 72,8)
    | 10 => some (peer c.table i + 80,8)
    | 13 => some (c.count + 16,8)
    | 18 => some (entry c.column c.q i,8)
    | 19 => some (c.count + 16,8)
    | 24 => some (c.count + 24,8)
    | 30 => some (entry c.column c.q i + 16,8)
    | 31 => some (c.count + 40,8)
    | 33 => some (peer c.table i + 160,8)
    | 50 => some (c.count + 32,8)
    | 70 => some (cell (c.list) j,4)
    | 74 => some (c.count + 8,8)
    | 77 => some (c.count,8)
    | _ => none
  event c.base k data

def phase (c : Call) (i j : Nat) (is : List (Fin 80)) :=
  is.map (mark c i j)

end Libp2p.Candidates.RISCV64
