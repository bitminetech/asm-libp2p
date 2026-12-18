import Models.ShellAcceptPendingARM64WindowsBoundary
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 62) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def indexPath : List (Fin 62) := [7]
def indexTrace (b : Word) (s : State) : List Observation :=
  [(b+28,[.read (indexPtr s) 8])]

def roomPath : List (Fin 62) := [8, 9, 10, 11, 12, 13]
def roomTrace (b : Word) (s : State) : List Observation :=
  [(b+32,[.read (events s) 8,.read (events s+8) 8]),
   (b+36,[.read (events s+16) 8]),
   (b+40,[]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[])]

def initPath : List (Fin 62) := [14, 15, 16, 17]
def initTrace (b : Word) (_s : State) : List Observation :=
  [(b+56,[]),
   (b+60,[]),
   (b+64,[]),
   (b+68,[])]

def testPath : List (Fin 62) := [18, 19, 20]
def testTrace (b : Word) (_s : State) (slot : Word) : List Observation :=
  [(b+72,[.read (slot) 8]),
   (b+76,[]),
   (b+80,[])]

def advancePath : List (Fin 62) := [21, 22, 23]
def advanceTrace (b : Word) (_s : State) : List Observation :=
  [(b+84,[]),
   (b+88,[]),
   (b+92,[])]

def fullPath : List (Fin 62) := [24]
def fullTrace (b : Word) (_s : State) : List Observation :=
  [(b+96,[])]

def acceptPath : List (Fin 62) := [25, 26, 27, 28, 29, 30, 31]
def acceptTrace (b : Word) (s : State) : List Observation :=
  [(b+100,[]),
   (b+104,[.write (frame s+192) 8]),
   (b+108,[.write (frame s+200) 8]),
   (b+112,[]),
   (b+116,[]),
   (b+120,[]),
   (b+124,[])]

def resultPath : List (Fin 62) := [32, 33, 34]
def resultTrace (b : Word) (s : State) : List Observation :=
  [(b+128,[.read (frame s+200) 8]),
   (b+132,[]),
   (b+136,[])]

def optionPath : List (Fin 62) := [35, 36, 37, 38, 39, 40, 41]
def optionTrace (b : Word) (s : State) : List Observation :=
  [(b+140,[]),
   (b+144,[]),
   (b+148,[]),
   (b+152,[.write (frame s+200) 8]),
   (b+156,[]),
   (b+160,[]),
   (b+164,[])]

def clearPath : List (Fin 62) := [42, 43]
def clearTrace (b : Word) (_s : State) (p : Word) : List Observation :=
  [(b+168,[.write (p+24) 8,.write (p+32) 8]),
   (b+172,[.write (p+40) 8,.write (p+48) 8])]

def addressPath : List (Fin 62) := [44, 45, 46, 47]
def addressTrace (b : Word) (_s : State) : List Observation :=
  [(b+176,[]),
   (b+180,[]),
   (b+184,[]),
   (b+188,[])]

def recordPath : List (Fin 62) := [48, 49, 50, 51, 52, 53, 54, 55]
def recordTrace (b : Word) (s : State) (slot p : Word) : List Observation :=
  [(b+192,[.write (slot) 8]),
   (b+196,[]),
   (b+200,[]),
   (b+204,[.write (p) 8,.write (p+8) 8]),
   (b+208,[.write (p+16) 8]),
   (b+212,[.read (events s+16) 8]),
   (b+216,[]),
   (b+220,[.write (events s+16) 8])]

def okPath : List (Fin 62) := [56]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+224,[])]

def leavePath : List (Fin 62) := [57, 58, 59, 60, 61]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+228,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+232,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+236,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+240,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+244,[])]

end Libp2p.ShellAcceptPending.ARM64.Windows
