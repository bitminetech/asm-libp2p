import Models.ShellBindARM64WindowsBoundary
namespace Libp2p.ShellBind.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 97) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def resultPtrPath : List (Fin 97) := [7]
def resultPtrTrace (b : Word) (_s : State) : List Observation :=
  [(b+28,[])]

def clearPath : List (Fin 97) := [8, 9, 10]
def clearTrace (b : Word) (s : State) : List Observation :=
  [(b+32,[.write (result s) 8,.write (result s+8) 8]),
   (b+36,[.write (result s+16) 8,.write (result s+24) 8]),
   (b+40,[.write (result s+32) 8,.write (result s+40) 8])]

def capacityPath : List (Fin 97) := [11, 12, 13, 14]
def capacityTrace (b : Word) (s : State) : List Observation :=
  [(b+44,[.read (context s+96) 8]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[])]

def familyTestPath : List (Fin 97) := [15, 16, 17, 18]
def familyTestTrace (b : Word) (s : State) : List Observation :=
  [(b+60,[.read (input s) 8]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[])]

def ipv6Path : List (Fin 97) := [19]
def ipv6Trace (b : Word) (_s : State) : List Observation :=
  [(b+76,[])]

def openSocketPath : List (Fin 97) := [20, 21, 22, 23]
def openSocketTrace (b : Word) (s : State) : List Observation :=
  [(b+80,[]),
   (b+84,[.write (frame s+96) 8]),
   (b+88,[]),
   (b+92,[])]

def openedPath : List (Fin 97) := [24, 25, 26]
def openedTrace (b : Word) (s : State) : List Observation :=
  [(b+96,[.read (frame s+96) 8]),
   (b+100,[]),
   (b+104,[])]

def keepSocketPath : List (Fin 97) := [27]
def keepSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+108,[])]

def v6TestPath : List (Fin 97) := [28, 29]
def v6TestTrace (b : Word) (_s : State) : List Observation :=
  [(b+112,[]),
   (b+116,[])]

def v6Path : List (Fin 97) := [30, 31, 32, 33, 34, 35, 36, 37]
def v6Trace (b : Word) (s : State) : List Observation :=
  [(b+120,[]),
   (b+124,[]),
   (b+128,[]),
   (b+132,[]),
   (b+136,[.write (frame s+200) 8]),
   (b+140,[]),
   (b+144,[]),
   (b+148,[])]

def recvBufPath : List (Fin 97) := [38, 39, 40, 41, 42, 43, 44, 45]
def recvBufTrace (b : Word) (s : State) : List Observation :=
  [(b+152,[]),
   (b+156,[]),
   (b+160,[]),
   (b+164,[]),
   (b+168,[.write (frame s+200) 8]),
   (b+172,[]),
   (b+176,[]),
   (b+180,[])]

def sendBufPath : List (Fin 97) := [46, 47, 48, 49, 50, 51, 52, 53]
def sendBufTrace (b : Word) (s : State) : List Observation :=
  [(b+184,[]),
   (b+188,[]),
   (b+192,[]),
   (b+196,[]),
   (b+200,[.write (frame s+200) 8]),
   (b+204,[]),
   (b+208,[]),
   (b+212,[])]

def sockaddrPath : List (Fin 97) := [54, 55, 56, 57]
def sockaddrTrace (b : Word) (_s : State) : List Observation :=
  [(b+216,[]),
   (b+220,[]),
   (b+224,[]),
   (b+228,[])]

def bindSocketPath : List (Fin 97) := [58, 59, 60, 61]
def bindSocketTrace (b : Word) (s : State) : List Observation :=
  [(b+232,[]),
   (b+236,[]),
   (b+240,[.read (frame s+192) 8]),
   (b+244,[])]

def bindSocketTestPath : List (Fin 97) := [62, 63]
def bindSocketTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+248,[]),
   (b+252,[])]

def localNamePath : List (Fin 97) := [64, 65, 66, 67, 68, 69]
def localNameTrace (b : Word) (s : State) : List Observation :=
  [(b+256,[]),
   (b+260,[.write (frame s+192) 8]),
   (b+264,[]),
   (b+268,[]),
   (b+272,[]),
   (b+276,[])]

def localNameTestPath : List (Fin 97) := [70, 71]
def localNameTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+280,[]),
   (b+284,[])]

def addressPath : List (Fin 97) := [72, 73, 74, 75]
def addressTrace (b : Word) (_s : State) : List Observation :=
  [(b+288,[]),
   (b+292,[]),
   (b+296,[]),
   (b+300,[])]

def installPath : List (Fin 97) := [76, 77, 78, 79, 80, 81, 82, 83]
def installTrace (b : Word) (s : State) (slot : Word) : List Observation :=
  [(b+304,[.read (context s+96) 8]),
   (b+308,[.write (result s+8) 8]),
   (b+312,[]),
   (b+316,[]),
   (b+320,[.write (slot) 8]),
   (b+324,[]),
   (b+328,[.write (context s+96) 8]),
   (b+332,[])]

def openFailedPath : List (Fin 97) := [84, 85]
def openFailedTrace (b : Word) (_s : State) : List Observation :=
  [(b+336,[]),
   (b+340,[])]

def lastErrorPath : List (Fin 97) := [86]
def lastErrorTrace (b : Word) (_s : State) : List Observation :=
  [(b+344,[])]

def closeSocketPath : List (Fin 97) := [87, 88, 89]
def closeSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+348,[]),
   (b+352,[]),
   (b+356,[])]

def failurePath : List (Fin 97) := [90]
def failureTrace (b : Word) (s : State) : List Observation :=
  [(b+360,[.write (result s) 8])]

def okPath : List (Fin 97) := [91]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+364,[])]

def leavePath : List (Fin 97) := [92, 93, 94, 95, 96]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+368,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+372,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+376,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+380,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+384,[])]

end Libp2p.ShellBind.ARM64.Windows
