import Requirements.SortScorePlan
import Models.SortScoreRISCV64Contract

noncomputable section
namespace Libp2p.SortScore.RISCV64

def startPath : List (Fin 66) := [0, 1]
def pickPath : List (Fin 66) := [2, 3, 4, 5, 6, 7, 8, 9]
def priorPath : List (Fin 66) := [27, 28, 29, 30, 31, 32, 33, 34, 35]
def firstPath : List (Fin 66) := [27]
def keepPath : List (Fin 66) := [52]
def shiftPath : List (Fin 66) := [52, 53, 54, 55, 56, 57, 58]
def putPath : List (Fin 66) := [59, 60, 61, 62, 63]
def donePath : List (Fin 66) := [2, 64, 65]
def newPosPath : List (Fin 66) := [10, 11, 12, 18, 19, 20, 21, 22, 23, 24, 26]
def newNegPath : List (Fin 66) := [10, 11, 12, 13, 14, 15, 16, 17, 26]
def newPNaNPath : List (Fin 66) := [10, 11, 12, 18, 19, 20, 25, 26]
def newNNaNPath : List (Fin 66) := [10, 11, 12, 13, 14, 15, 25, 26]
def oldPosPath : List (Fin 66) := [36, 37, 38, 44, 45, 46, 47, 48, 49, 50]
def oldNegPath : List (Fin 66) := [36, 37, 38, 39, 40, 41, 42, 43]
def oldPNaNPath : List (Fin 66) := [36, 37, 38, 44, 45, 46, 51]
def oldNNaNPath : List (Fin 66) := [36, 37, 38, 39, 40, 41, 51]

def newKey (x : Word) : List (Fin 66) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then newPNaNPath else newPosPath
  else if 0xfff0000000000000 < x then newNNaNPath else newNegPath

def oldKey (x : Word) : List (Fin 66) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then oldPNaNPath else oldPosPath
  else if 0xfff0000000000000 < x then oldNNaNPath else oldNegPath

def mark (b count list peers : Word) (j : Nat) (x : Peer) (i : Fin 66) : Observation :=
  event b i (match i.val with
    | 0 => some (count,8)
    | 5 | 31 | 53 => some (cell list j,4)
    | 9 | 35 => some (field peers x,8)
    | 56 => some (cell list (j+1),4)
    | 61 => some (cell list j,4)
    | _ => none)

def phase (c : Call) (j : Nat) (x : Peer) (is : List (Fin 66)) :=
  is.map (mark c.base c.count c.list c.table j x)

def slice (c : Call) (q : Request) : Tag → List Observation
  | .pick i x => phase c i x pickPath ++ phase c i x (newKey (q.score x))
  | .first => phase c 0 0 firstPath
  | .keep j y => phase c j y priorPath ++
      (phase c j y (oldKey (q.score y)) ++ phase c j y keepPath)
  | .shift j y => phase c j y priorPath ++
      (phase c j y (oldKey (q.score y)) ++ phase c j y shiftPath)
  | .put j => phase c j 0 putPath

def events (c : Call) (q : Request) (xs : List Tag) :=
  phase c 0 0 startPath ++ (xs.flatMap (slice c q) ++ phase c 0 0 donePath)

end Libp2p.SortScore.RISCV64
