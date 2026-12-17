import Requirements.Candidates
import Models.CandidatesARM64Contract

namespace Libp2p.Candidates.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation)

def startPath : List (Fin 81) := [0, 1]
def checkPath : List (Fin 81) := [2, 3, 4]
def statusPath : List (Fin 81) := [5, 6, 7]
def flagPath : List (Fin 81) := [8, 9, 10]
def streamPath : List (Fin 81) := [11, 12, 13, 14]
def outboundPath : List (Fin 81) := [15, 16, 17]
def requirePath : List (Fin 81) := [18, 19]
def memberPath : List (Fin 81) := [20, 21, 22, 23, 24, 25, 26]
def refusePath : List (Fin 81) := [27, 28, 29, 30]
def backoffPath : List (Fin 81) := [31, 32]
def timePath : List (Fin 81) := [33, 34, 35, 36]
def scorePath : List (Fin 81) := [37]
def thresholdPath : List (Fin 81) := [53]
def cmpPath : List (Fin 81) := [69, 70]
def emitPath : List (Fin 81) := [71, 72]
def nextPath : List (Fin 81) := [73, 74, 75, 76, 77]
def finishPath : List (Fin 81) := [78, 79, 80]
def newPosPath : List (Fin 81) := [38, 39, 40, 46, 47, 48, 49, 50, 51]
def newNegPath : List (Fin 81) := [38, 39, 40, 41, 42, 43, 44, 45]
def newPNaNPath : List (Fin 81) := [38, 39, 40, 46, 47, 48, 52]
def newNNaNPath : List (Fin 81) := [38, 39, 40, 41, 42, 43, 52]
def oldPosPath : List (Fin 81) := [54, 55, 56, 62, 63, 64, 65, 66, 67]
def oldNegPath : List (Fin 81) := [54, 55, 56, 57, 58, 59, 60, 61]
def oldPNaNPath : List (Fin 81) := [54, 55, 56, 62, 63, 64, 68]
def oldNNaNPath : List (Fin 81) := [54, 55, 56, 57, 58, 59, 68]

def newKey (x : Word) : List (Fin 81) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then newPNaNPath else newPosPath
  else if 0xfff0000000000000 < x then newNNaNPath else newNegPath

def oldKey (x : Word) : List (Fin 81) :=
  if x < 0x8000000000000000 then
    if 0x7ff0000000000000 < x then oldPNaNPath else oldPosPath
  else if 0xfff0000000000000 < x then oldNNaNPath else oldNegPath

def mark (b : Word) (s : State) (q : Request) (i j : Nat) (k : Fin 81) : Observation :=
  let data : List Access := match k.val with
    | 2 => [.read (arg s) 8]
    | 5 => [.read (peer (peers s) i + 4) 4]
    | 8 => [.read (peer (peers s) i + 72) 8]
    | 11 => [.read (peer (peers s) i + 80) 8]
    | 15 => [.read (arg s + 16) 8]
    | 20 => [.read (entry (column s) q i) 8]
    | 21 => [.read (arg s + 16) 8]
    | 27 => [.read (arg s + 24) 8]
    | 33 => [.read (entry (column s) q i + 16) 8]
    | 34 => [.read (arg s + 40) 8]
    | 37 => [.read (peer (peers s) i + 160) 8]
    | 53 => [.read (arg s + 32) 8]
    | 71 => [.write (cell (ptr s) j) 4]
    | 75 => [.read (arg s + 8) 8]
    | 78 => [.write (arg s) 8]
    | _ => []
  (b+word (4*k.val),data)

def phase (b : Word) (s : State) (q : Request) (i j : Nat) (is : List (Fin 81)) :=
  is.map (mark b s q i j)

end Libp2p.Candidates.ARM64
