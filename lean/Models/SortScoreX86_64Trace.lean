import Requirements.SortScorePlan
import Models.SortScoreX86_64Contract

namespace Libp2p.SortScore.X86_64
open X86
open VarintPut.X86_64 (Observation)

def startPath : List (Fin 62) := [0, 1]
def pickPath : List (Fin 62) := [2, 3, 4, 5, 6, 7]
def priorPath : List (Fin 62) := [26, 27, 28, 29, 30, 31, 32]
def firstPath : List (Fin 62) := [26, 27]
def keepPath : List (Fin 62) := [50, 51]
def shiftPath : List (Fin 62) := [50, 51, 52, 53, 54, 55, 56]
def putPath : List (Fin 62) := [57, 58, 59]
def donePath : List (Fin 62) := [2, 3, 60, 61]
def newPosPath : List (Fin 62) := [8, 9, 10, 18, 19, 20, 21, 22, 23, 25]
def newNegPath : List (Fin 62) := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 25]
def newPNaNPath : List (Fin 62) := [8, 9, 10, 18, 19, 20, 24, 25]
def newNNaNPath : List (Fin 62) := [8, 9, 10, 11, 12, 13, 24, 25]
def oldPosPath : List (Fin 62) := [33, 34, 35, 43, 44, 45, 46, 47, 48]
def oldNegPath : List (Fin 62) := [33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
def oldPNaNPath : List (Fin 62) := [33, 34, 35, 43, 44, 45, 49]
def oldNNaNPath : List (Fin 62) := [33, 34, 35, 36, 37, 38, 49]

def newKey (x : Word) : List (Fin 62) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then newPNaNPath else newPosPath
  else if 0xfff0000000000000 < x then newNNaNPath else newNegPath

def oldKey (x : Word) : List (Fin 62) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then oldPNaNPath else oldPosPath
  else if 0xfff0000000000000 < x then oldNNaNPath else oldNegPath

def mark (b count list peers sp : Word) (j : Nat) (x : Peer) (i : Fin 62) : Observation :=
  let load := match i.val with
    | 0 => some (count,8)
    | 4 | 29 | 53 => some (cell list j,4)
    | 7 | 32 => some (field peers x,8)
    | 61 => some (sp,8)
    | _ => none
  let store := match i.val with
    | 54 => some (cell list (j+1),4)
    | 57 => some (cell list j,4)
    | _ => none
  ⟨b+word offsets[i.val]!,instructions[i.val]!.len,load,store⟩

def phase (b : Word) (s : Cpu) (j : Nat) (x : Peer) (is : List (Fin 62)) :=
  is.map (mark b (arg s) (ptr s) (table s) s.regs.rsp j x)

def slice (b : Word) (s : Cpu) (q : Request) : Tag → List Observation
  | .pick i x => phase b s i x pickPath ++ phase b s i x (newKey (q.score x))
  | .first => phase b s 0 0 firstPath
  | .keep j y => phase b s j y priorPath ++
      (phase b s j y (oldKey (q.score y)) ++ phase b s j y keepPath)
  | .shift j y => phase b s j y priorPath ++
      (phase b s j y (oldKey (q.score y)) ++ phase b s j y shiftPath)
  | .put j => phase b s j 0 putPath

def events (b : Word) (s : Cpu) (q : Request) (xs : List Tag) :=
  phase b s 0 0 startPath ++ (xs.flatMap (slice b s q) ++ phase b s 0 0 donePath)

end Libp2p.SortScore.X86_64
