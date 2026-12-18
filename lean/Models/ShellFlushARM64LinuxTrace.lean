import Models.ShellFlushARM64LinuxBoundary
namespace Libp2p.ShellFlush.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 70) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def emptyPath : List (Fin 70) := [7, 8]
def emptyTrace (b : Word) (s : State) : List Observation :=
  [(b+28,[.read (context s+24) 8]),
   (b+32,[])]

def roomPath : List (Fin 70) := [9, 10, 11, 12, 13, 14, 15]
def roomTrace (b : Word) (s : State) : List Observation :=
  [(b+36,[.read (events s) 8,.read (events s+8) 8]),
   (b+40,[.read (events s+16) 8]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[])]

def readyPath : List (Fin 70) := [16, 17]
def readyTrace (b : Word) (_s : State) : List Observation :=
  [(b+64,[]),
   (b+68,[])]

def sendPath : List (Fin 70) := [18, 19, 20, 21, 22, 23, 24, 25]
def sendTrace (b : Word) (s : State) : List Observation :=
  [(b+72,[.read (context s) 8]),
   (b+76,[]),
   (b+80,[]),
   (b+84,[]),
   (b+88,[]),
   (b+92,[]),
   (b+96,[]),
   (b+100,[])]

def replyPath : List (Fin 70) := [27, 28]
def replyTrace (b : Word) (_s : State) : List Observation :=
  [(b+108,[]),
   (b+112,[])]

def zeroPath : List (Fin 70) := [29]
def zeroTrace (b : Word) (_s : State) : List Observation :=
  [(b+116,[])]

def testPath : List (Fin 70) := [30, 31]
def testTrace (b : Word) (_s : State) : List Observation :=
  [(b+120,[]),
   (b+124,[])]

def creditPath : List (Fin 70) := [32, 33, 34]
def creditTrace (b : Word) (_s : State) : List Observation :=
  [(b+128,[]),
   (b+132,[]),
   (b+136,[])]

def compactPath : List (Fin 70) := [35]
def compactTrace (b : Word) (_s : State) : List Observation :=
  [(b+140,[])]

def movePath : List (Fin 70) := [36, 37, 38, 39, 40, 41, 42, 43, 44]
def moveTrace (b : Word) (s : State) : List Observation :=
  [(b+144,[]),
   (b+148,[]),
   (b+152,[.write (frame s+96) 8,.write (frame s+104) 8]),
   (b+156,[.write (frame s+112) 8,.write (frame s+120) 8]),
   (b+160,[]),
   (b+164,[.write (frame s+128) 8,.write (frame s+136) 8]),
   (b+168,[]),
   (b+172,[]),
   (b+176,[])]

def countPath : List (Fin 70) := [45]
def countTrace (b : Word) (s : State) : List Observation :=
  [(b+180,[.write (context s+24) 8])]

def notifyPath : List (Fin 70) := [46, 47, 48, 49, 50, 51, 52, 53]
def notifyTrace (b : Word) (s : State) : List Observation :=
  [(b+184,[]),
   (b+188,[]),
   (b+192,[.read (context s+8) 8]),
   (b+196,[]),
   (b+200,[.write (frame s+96) 8,.write (frame s+104) 8]),
   (b+204,[.write (frame s+112) 8]),
   (b+208,[]),
   (b+212,[])]

def normalPath : List (Fin 70) := [54]
def normalTrace (b : Word) (_s : State) : List Observation :=
  [(b+216,[])]

def skipPath : List (Fin 70) := [55]
def skipTrace (b : Word) (_s : State) : List Observation :=
  [(b+220,[])]

def failedPath : List (Fin 70) := [56, 57]
def failedTrace (b : Word) (_s : State) : List Observation :=
  [(b+224,[]),
   (b+228,[])]

def dropPath : List (Fin 70) := [58, 59, 60, 61, 62, 63]
def dropTrace (b : Word) (s : State) : List Observation :=
  [(b+232,[]),
   (b+236,[]),
   (b+240,[]),
   (b+244,[.write (frame s+96) 8]),
   (b+248,[]),
   (b+252,[])]

def okPath : List (Fin 70) := [64]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+256,[])]

def leavePath : List (Fin 70) := [65, 66, 67, 68, 69]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+260,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+264,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+268,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+272,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+276,[])]

end Libp2p.ShellFlush.ARM64.Linux
