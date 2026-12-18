import Models.ShellFlushARM64MacOSBoundary
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 72) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def emptyPath : List (Fin 72) := [7, 8]
def emptyTrace (b : Word) (s : State) : List Observation :=
  [(b+28,[.read (context s+24) 8]),
   (b+32,[])]

def roomPath : List (Fin 72) := [9, 10, 11, 12, 13, 14, 15]
def roomTrace (b : Word) (s : State) : List Observation :=
  [(b+36,[.read (events s) 8,.read (events s+8) 8]),
   (b+40,[.read (events s+16) 8]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[])]

def readyPath : List (Fin 72) := [16, 17]
def readyTrace (b : Word) (_s : State) : List Observation :=
  [(b+64,[]),
   (b+68,[])]

def sendPath : List (Fin 72) := [18, 19, 20, 21, 22, 23]
def sendTrace (b : Word) (s : State) : List Observation :=
  [(b+72,[.read (context s) 8]),
   (b+76,[]),
   (b+80,[]),
   (b+84,[]),
   (b+88,[]),
   (b+92,[])]

def replyPath : List (Fin 72) := [29, 30]
def replyTrace (b : Word) (_s : State) : List Observation :=
  [(b+116,[]),
   (b+120,[])]

def zeroPath : List (Fin 72) := [31]
def zeroTrace (b : Word) (_s : State) : List Observation :=
  [(b+124,[])]

def testPath : List (Fin 72) := [32, 33]
def testTrace (b : Word) (_s : State) : List Observation :=
  [(b+128,[]),
   (b+132,[])]

def creditPath : List (Fin 72) := [34, 35, 36]
def creditTrace (b : Word) (_s : State) : List Observation :=
  [(b+136,[]),
   (b+140,[]),
   (b+144,[])]

def compactPath : List (Fin 72) := [37]
def compactTrace (b : Word) (_s : State) : List Observation :=
  [(b+148,[])]

def movePath : List (Fin 72) := [38, 39, 40, 41, 42, 43, 44, 45, 46]
def moveTrace (b : Word) (s : State) : List Observation :=
  [(b+152,[]),
   (b+156,[]),
   (b+160,[.write (frame s+96) 8,.write (frame s+104) 8]),
   (b+164,[.write (frame s+112) 8,.write (frame s+120) 8]),
   (b+168,[]),
   (b+172,[.write (frame s+128) 8,.write (frame s+136) 8]),
   (b+176,[]),
   (b+180,[]),
   (b+184,[])]

def countPath : List (Fin 72) := [47]
def countTrace (b : Word) (s : State) : List Observation :=
  [(b+188,[.write (context s+24) 8])]

def notifyPath : List (Fin 72) := [48, 49, 50, 51, 52, 53, 54, 55]
def notifyTrace (b : Word) (s : State) : List Observation :=
  [(b+192,[]),
   (b+196,[]),
   (b+200,[.read (context s+8) 8]),
   (b+204,[]),
   (b+208,[.write (frame s+96) 8,.write (frame s+104) 8]),
   (b+212,[.write (frame s+112) 8]),
   (b+216,[]),
   (b+220,[])]

def normalPath : List (Fin 72) := [56]
def normalTrace (b : Word) (_s : State) : List Observation :=
  [(b+224,[])]

def skipPath : List (Fin 72) := [57]
def skipTrace (b : Word) (_s : State) : List Observation :=
  [(b+228,[])]

def failedPath : List (Fin 72) := [58, 59]
def failedTrace (b : Word) (_s : State) : List Observation :=
  [(b+232,[]),
   (b+236,[])]

def dropPath : List (Fin 72) := [60, 61, 62, 63, 64, 65]
def dropTrace (b : Word) (s : State) : List Observation :=
  [(b+240,[]),
   (b+244,[]),
   (b+248,[]),
   (b+252,[.write (frame s+96) 8]),
   (b+256,[]),
   (b+260,[])]

def okPath : List (Fin 72) := [66]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+264,[])]

def leavePath : List (Fin 72) := [67, 68, 69, 70, 71]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+268,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+272,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+276,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+280,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+284,[])]

def checkPath : List (Fin 72) := [24, 25]
def checkTrace (b : Word) (_s : State) : List Observation :=
  [(b+96,[]),
   (b+100,[])]

def errnoPath : List (Fin 72) := [26]
def errnoTrace (b : Word) (_s : State) : List Observation :=
  [(b+104,[])]

def negativePath : List (Fin 72) := [27, 28]
def negativeTrace (b tls : Word) : List Observation :=
  [(b+108,[.read (tls) 4]),
   (b+112,[])]

end Libp2p.ShellFlush.ARM64.MacOS
