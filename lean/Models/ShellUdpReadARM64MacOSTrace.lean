import Models.ShellUdpReadARM64MacOSBoundary
namespace Libp2p.ShellUdpRead.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 51) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def indexPath : List (Fin 51) := [7, 8, 9]
def indexTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+28,[.read (indexPtr s) 8]),
   (b+32,[]),
   (b+36,[.read (socketPtr s q) 8])]

def roomPath : List (Fin 51) := [10, 11, 12, 13, 14, 15]
def roomTrace (b : Word) (s : State) : List Observation :=
  [(b+40,[.read (events s) 8,.read (events s+8) 8]),
   (b+44,[.read (events s+16) 8]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[])]

def preparePath : List (Fin 51) := [16, 17, 18, 19]
def prepareTrace (b : Word) (s : State) : List Observation :=
  [(b+64,[]),
   (b+68,[]),
   (b+72,[]),
   (b+76,[.write (desc s+128) 8])]

def receivePath : List (Fin 51) := [20, 21, 22, 23, 24, 25, 26]
def receiveTrace (b : Word) (_s : State) : List Observation :=
  [(b+80,[]),
   (b+84,[]),
   (b+88,[]),
   (b+92,[]),
   (b+96,[]),
   (b+100,[]),
   (b+104,[])]

def resultPath : List (Fin 51) := [27, 28]
def resultTrace (b : Word) (_s : State) : List Observation :=
  [(b+108,[]),
   (b+112,[])]

def addressPath : List (Fin 51) := [29, 30, 31, 32, 33]
def addressTrace (b : Word) (_s : State) : List Observation :=
  [(b+116,[]),
   (b+120,[]),
   (b+124,[]),
   (b+128,[]),
   (b+132,[])]

def testPath : List (Fin 51) := [34]
def testTrace (b : Word) (_s : State) : List Observation :=
  [(b+136,[])]

def recordPath : List (Fin 51) := [35, 36, 37, 38, 39, 40, 41, 42, 43, 44]
def recordTrace (b : Word) (s : State) (p : Word) : List Observation :=
  [(b+140,[]),
   (b+144,[]),
   (b+148,[]),
   (b+152,[.write (p) 8,.write (p+8) 8]),
   (b+156,[.write (p+16) 8]),
   (b+160,[.write (p+56) 8]),
   (b+164,[.read (events s+16) 8]),
   (b+168,[]),
   (b+172,[.write (events s+16) 8]),
   (b+176,[])]

def okPath : List (Fin 51) := [45]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+180,[])]

def leavePath : List (Fin 51) := [46, 47, 48, 49, 50]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+184,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+188,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+192,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+196,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+200,[])]

end Libp2p.ShellUdpRead.ARM64.MacOS
