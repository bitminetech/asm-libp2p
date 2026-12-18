import Models.ShellFlushARM64WindowsBoundary
namespace Libp2p.ShellFlush.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 74) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def emptyPath : List (Fin 74) := [7, 8]
def emptyTrace (b : Word) (s : State) : List Observation :=
  [(b+28,[.read (context s+24) 8]),
   (b+32,[])]

def roomPath : List (Fin 74) := [9, 10, 11, 12, 13, 14, 15]
def roomTrace (b : Word) (s : State) : List Observation :=
  [(b+36,[.read (events s) 8,.read (events s+8) 8]),
   (b+40,[.read (events s+16) 8]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[])]

def readyPath : List (Fin 74) := [16, 17]
def readyTrace (b : Word) (_s : State) : List Observation :=
  [(b+64,[]),
   (b+68,[])]

def sendPath : List (Fin 74) := [18, 19, 20, 21, 22, 23]
def sendTrace (b : Word) (s : State) : List Observation :=
  [(b+72,[.read (context s) 8]),
   (b+76,[]),
   (b+80,[]),
   (b+84,[]),
   (b+88,[]),
   (b+92,[])]

def replyPath : List (Fin 74) := [30, 31, 32]
def replyTrace (b : Word) (_s : State) : List Observation :=
  [(b+120,[]),
   (b+124,[]),
   (b+128,[])]

def zeroPath : List (Fin 74) := [33]
def zeroTrace (b : Word) (_s : State) : List Observation :=
  [(b+132,[])]

def testPath : List (Fin 74) := [34, 35]
def testTrace (b : Word) (_s : State) : List Observation :=
  [(b+136,[]),
   (b+140,[])]

def creditPath : List (Fin 74) := [36, 37, 38]
def creditTrace (b : Word) (_s : State) : List Observation :=
  [(b+144,[]),
   (b+148,[]),
   (b+152,[])]

def compactPath : List (Fin 74) := [39]
def compactTrace (b : Word) (_s : State) : List Observation :=
  [(b+156,[])]

def movePath : List (Fin 74) := [40, 41, 42, 43, 44, 45, 46, 47, 48]
def moveTrace (b : Word) (s : State) : List Observation :=
  [(b+160,[]),
   (b+164,[]),
   (b+168,[.write (frame s+96) 8,.write (frame s+104) 8]),
   (b+172,[.write (frame s+112) 8,.write (frame s+120) 8]),
   (b+176,[]),
   (b+180,[.write (frame s+128) 8,.write (frame s+136) 8]),
   (b+184,[]),
   (b+188,[]),
   (b+192,[])]

def countPath : List (Fin 74) := [49]
def countTrace (b : Word) (s : State) : List Observation :=
  [(b+196,[.write (context s+24) 8])]

def notifyPath : List (Fin 74) := [50, 51, 52, 53, 54, 55, 56, 57]
def notifyTrace (b : Word) (s : State) : List Observation :=
  [(b+200,[]),
   (b+204,[]),
   (b+208,[.read (context s+8) 8]),
   (b+212,[]),
   (b+216,[.write (frame s+96) 8,.write (frame s+104) 8]),
   (b+220,[.write (frame s+112) 8]),
   (b+224,[]),
   (b+228,[])]

def normalPath : List (Fin 74) := [58]
def normalTrace (b : Word) (_s : State) : List Observation :=
  [(b+232,[])]

def skipPath : List (Fin 74) := [59]
def skipTrace (b : Word) (_s : State) : List Observation :=
  [(b+236,[])]

def failedPath : List (Fin 74) := [60, 61]
def failedTrace (b : Word) (_s : State) : List Observation :=
  [(b+240,[]),
   (b+244,[])]

def dropPath : List (Fin 74) := [62, 63, 64, 65, 66, 67]
def dropTrace (b : Word) (s : State) : List Observation :=
  [(b+248,[]),
   (b+252,[]),
   (b+256,[]),
   (b+260,[.write (frame s+96) 8]),
   (b+264,[]),
   (b+268,[])]

def okPath : List (Fin 74) := [68]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+272,[])]

def leavePath : List (Fin 74) := [69, 70, 71, 72, 73]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+276,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+280,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+284,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+288,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+292,[])]

def checkPath : List (Fin 74) := [24, 25, 26]
def checkTrace (b : Word) (_s : State) : List Observation :=
  [(b+96,[]),
   (b+100,[]),
   (b+104,[])]

def errnoPath : List (Fin 74) := [27]
def errnoTrace (b : Word) (_s : State) : List Observation :=
  [(b+108,[])]

def negativePath : List (Fin 74) := [28, 29]
def negativeTrace (b : Word) (_s : State) : List Observation :=
  [(b+112,[]),
   (b+116,[])]

end Libp2p.ShellFlush.ARM64.Windows
