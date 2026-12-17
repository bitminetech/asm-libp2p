import Requirements.SortScorePlan
import Models.SortScoreARM64Contract

namespace Libp2p.SortScore.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation)

def startPath : List (Fin 58) := [0, 1]
def pickPath : List (Fin 58) := [2, 3, 4, 5, 6, 7, 8]
def priorPath : List (Fin 58) := [25, 26, 27, 28, 29, 30, 31]
def firstPath : List (Fin 58) := [25]
def keepPath : List (Fin 58) := [47, 48]
def shiftPath : List (Fin 58) := [47, 48, 49, 50, 51, 52]
def putPath : List (Fin 58) := [53, 54, 55]
def donePath : List (Fin 58) := [2, 3, 56, 57]
def newPosPath : List (Fin 58) := [9, 10, 11, 17, 18, 19, 20, 21, 22, 24]
def newNegPath : List (Fin 58) := [9, 10, 11, 12, 13, 14, 15, 16, 24]
def newPNaNPath : List (Fin 58) := [9, 10, 11, 17, 18, 19, 23, 24]
def newNNaNPath : List (Fin 58) := [9, 10, 11, 12, 13, 14, 23, 24]
def oldPosPath : List (Fin 58) := [32, 33, 34, 40, 41, 42, 43, 44, 45]
def oldNegPath : List (Fin 58) := [32, 33, 34, 35, 36, 37, 38, 39]
def oldPNaNPath : List (Fin 58) := [32, 33, 34, 40, 41, 42, 46]
def oldNNaNPath : List (Fin 58) := [32, 33, 34, 35, 36, 37, 46]

def newKey (x : Word) : List (Fin 58) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then newPNaNPath else newPosPath
  else if 0xfff0000000000000 < x then newNNaNPath else newNegPath

def oldKey (x : Word) : List (Fin 58) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then oldPNaNPath else oldPosPath
  else if 0xfff0000000000000 < x then oldNNaNPath else oldNegPath

def mark (b count list peers : Word) (j : Nat) (x : Peer) (i : Fin 58) : Observation :=
  let data : List Access := match i.val with
    | 0 => [.read count 8]
    | 4 | 27 | 49 => [.read (cell list j) 4]
    | 8 | 31 => [.read (field peers x) 8]
    | 50 => [.write (cell list (j+1)) 4]
    | 53 => [.write (cell list j) 4]
    | _ => []
  (b+word (4*i.val),data)

def phase (b : Word) (s : State) (j : Nat) (x : Peer) (is : List (Fin 58)) :=
  is.map (mark b (arg s) (ptr s) (table s) j x)

def slice (b : Word) (s : State) (q : Request) : Tag → List Observation
  | .pick i x => phase b s i x pickPath ++ phase b s i x (newKey (q.score x))
  | .first => phase b s 0 0 firstPath
  | .keep j y => phase b s j y priorPath ++
      (phase b s j y (oldKey (q.score y)) ++ phase b s j y keepPath)
  | .shift j y => phase b s j y priorPath ++
      (phase b s j y (oldKey (q.score y)) ++ phase b s j y shiftPath)
  | .put j => phase b s j 0 putPath

def events (b : Word) (s : State) (q : Request) (xs : List Tag) :=
  phase b s 0 0 startPath ++ (xs.flatMap (slice b s q) ++ phase b s 0 0 donePath)

end Libp2p.SortScore.ARM64
