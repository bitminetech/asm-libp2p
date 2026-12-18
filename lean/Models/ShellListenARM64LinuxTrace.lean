import Models.ShellListenARM64LinuxBoundary
namespace Libp2p.ShellListen.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 99) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def resultPtrPath : List (Fin 99) := [7]
def resultPtrTrace (b : Word) (_s : State) : List Observation :=
  [(b+28,[])]

def clearPath : List (Fin 99) := [8, 9, 10]
def clearTrace (b : Word) (s : State) : List Observation :=
  [(b+32,[.write (result s) 8,.write (result s+8) 8]),
   (b+36,[.write (result s+16) 8,.write (result s+24) 8]),
   (b+40,[.write (result s+32) 8])]

def capacityPath : List (Fin 99) := [11, 12, 13, 14]
def capacityTrace (b : Word) (s : State) : List Observation :=
  [(b+44,[.read (context s+32) 8]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[])]

def familyTestPath : List (Fin 99) := [15, 16, 17, 18]
def familyTestTrace (b : Word) (s : State) : List Observation :=
  [(b+60,[.read (input s) 8]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[])]

def ipv6Path : List (Fin 99) := [19]
def ipv6Trace (b : Word) (_s : State) : List Observation :=
  [(b+76,[])]

def openSocketPath : List (Fin 99) := [20, 21, 22, 23, 24]
def openSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+80,[]),
   (b+84,[]),
   (b+88,[]),
   (b+92,[]),
   (b+96,[])]

def openedPath : List (Fin 99) := [26, 27]
def openedTrace (b : Word) (_s : State) : List Observation :=
  [(b+104,[]),
   (b+108,[])]

def keepSocketPath : List (Fin 99) := [28]
def keepSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+112,[])]

def listenOptPath : List (Fin 99) := [29, 30, 31, 32, 33, 34, 35, 36]
def listenOptTrace (b : Word) (s : State) : List Observation :=
  [(b+116,[]),
   (b+120,[]),
   (b+124,[]),
   (b+128,[]),
   (b+132,[.write (frame s+200) 8]),
   (b+136,[]),
   (b+140,[]),
   (b+144,[])]

def v6TestPath : List (Fin 99) := [38, 39]
def v6TestTrace (b : Word) (_s : State) : List Observation :=
  [(b+152,[]),
   (b+156,[])]

def v6Path : List (Fin 99) := [40, 41, 42, 43, 44, 45, 46, 47]
def v6Trace (b : Word) (s : State) : List Observation :=
  [(b+160,[]),
   (b+164,[]),
   (b+168,[]),
   (b+172,[]),
   (b+176,[.write (frame s+200) 8]),
   (b+180,[]),
   (b+184,[]),
   (b+188,[])]

def sockaddrPath : List (Fin 99) := [49, 50, 51, 52]
def sockaddrTrace (b : Word) (_s : State) : List Observation :=
  [(b+196,[]),
   (b+200,[]),
   (b+204,[]),
   (b+208,[])]

def bindSocketPath : List (Fin 99) := [53, 54, 55, 56]
def bindSocketTrace (b : Word) (s : State) : List Observation :=
  [(b+212,[]),
   (b+216,[]),
   (b+220,[.read (frame s+192) 8]),
   (b+224,[])]

def bindSocketTestPath : List (Fin 99) := [58, 59]
def bindSocketTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+232,[]),
   (b+236,[])]

def listenSocketPath : List (Fin 99) := [60, 61, 62]
def listenSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+240,[]),
   (b+244,[]),
   (b+248,[])]

def listenSocketTestPath : List (Fin 99) := [64, 65]
def listenSocketTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+256,[]),
   (b+260,[])]

def localNamePath : List (Fin 99) := [66, 67, 68, 69, 70, 71]
def localNameTrace (b : Word) (s : State) : List Observation :=
  [(b+264,[]),
   (b+268,[.write (frame s+192) 8]),
   (b+272,[]),
   (b+276,[]),
   (b+280,[]),
   (b+284,[])]

def localNameTestPath : List (Fin 99) := [73, 74]
def localNameTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+292,[]),
   (b+296,[])]

def addressPath : List (Fin 99) := [75, 76, 77, 78]
def addressTrace (b : Word) (_s : State) : List Observation :=
  [(b+300,[]),
   (b+304,[]),
   (b+308,[]),
   (b+312,[])]

def installPath : List (Fin 99) := [79, 80, 81, 82, 83, 84, 85]
def installTrace (b : Word) (s : State) (slot : Word) : List Observation :=
  [(b+316,[.read (context s+32) 8]),
   (b+320,[]),
   (b+324,[]),
   (b+328,[.write (slot) 8]),
   (b+332,[]),
   (b+336,[.write (context s+32) 8]),
   (b+340,[])]

def openFailedPath : List (Fin 99) := [86, 87]
def openFailedTrace (b : Word) (_s : State) : List Observation :=
  [(b+344,[]),
   (b+348,[])]

def closeSocketPath : List (Fin 99) := [88, 89, 90]
def closeSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+352,[]),
   (b+356,[]),
   (b+360,[])]

def failurePath : List (Fin 99) := [92]
def failureTrace (b : Word) (s : State) : List Observation :=
  [(b+368,[.write (result s) 8])]

def okPath : List (Fin 99) := [93]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+372,[])]

def leavePath : List (Fin 99) := [94, 95, 96, 97, 98]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+376,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+380,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+384,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+388,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+392,[])]

end Libp2p.ShellListen.ARM64.Linux
