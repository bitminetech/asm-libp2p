import Models.ShellBindARM64LinuxBoundary
namespace Libp2p.ShellBind.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 103) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def resultPtrPath : List (Fin 103) := [7]
def resultPtrTrace (b : Word) (_s : State) : List Observation :=
  [(b+28,[])]

def clearPath : List (Fin 103) := [8, 9, 10]
def clearTrace (b : Word) (s : State) : List Observation :=
  [(b+32,[.write (result s) 8,.write (result s+8) 8]),
   (b+36,[.write (result s+16) 8,.write (result s+24) 8]),
   (b+40,[.write (result s+32) 8,.write (result s+40) 8])]

def capacityPath : List (Fin 103) := [11, 12, 13, 14]
def capacityTrace (b : Word) (s : State) : List Observation :=
  [(b+44,[.read (context s+96) 8]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[])]

def familyTestPath : List (Fin 103) := [15, 16, 17, 18]
def familyTestTrace (b : Word) (s : State) : List Observation :=
  [(b+60,[.read (input s) 8]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[])]

def ipv6Path : List (Fin 103) := [19]
def ipv6Trace (b : Word) (_s : State) : List Observation :=
  [(b+76,[])]

def openSocketPath : List (Fin 103) := [20, 21, 22, 23, 24]
def openSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+80,[]),
   (b+84,[]),
   (b+88,[]),
   (b+92,[]),
   (b+96,[])]

def openedPath : List (Fin 103) := [26, 27]
def openedTrace (b : Word) (_s : State) : List Observation :=
  [(b+104,[]),
   (b+108,[])]

def keepSocketPath : List (Fin 103) := [28]
def keepSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+112,[])]

def v6TestPath : List (Fin 103) := [29, 30]
def v6TestTrace (b : Word) (_s : State) : List Observation :=
  [(b+116,[]),
   (b+120,[])]

def v6Path : List (Fin 103) := [31, 32, 33, 34, 35, 36, 37, 38]
def v6Trace (b : Word) (s : State) : List Observation :=
  [(b+124,[]),
   (b+128,[]),
   (b+132,[]),
   (b+136,[]),
   (b+140,[.write (frame s+200) 8]),
   (b+144,[]),
   (b+148,[]),
   (b+152,[])]

def recvBufPath : List (Fin 103) := [40, 41, 42, 43, 44, 45, 46, 47]
def recvBufTrace (b : Word) (s : State) : List Observation :=
  [(b+160,[]),
   (b+164,[]),
   (b+168,[]),
   (b+172,[]),
   (b+176,[.write (frame s+200) 8]),
   (b+180,[]),
   (b+184,[]),
   (b+188,[])]

def sendBufPath : List (Fin 103) := [49, 50, 51, 52, 53, 54, 55, 56]
def sendBufTrace (b : Word) (s : State) : List Observation :=
  [(b+196,[]),
   (b+200,[]),
   (b+204,[]),
   (b+208,[]),
   (b+212,[.write (frame s+200) 8]),
   (b+216,[]),
   (b+220,[]),
   (b+224,[])]

def sockaddrPath : List (Fin 103) := [58, 59, 60, 61]
def sockaddrTrace (b : Word) (_s : State) : List Observation :=
  [(b+232,[]),
   (b+236,[]),
   (b+240,[]),
   (b+244,[])]

def bindSocketPath : List (Fin 103) := [62, 63, 64, 65]
def bindSocketTrace (b : Word) (s : State) : List Observation :=
  [(b+248,[]),
   (b+252,[]),
   (b+256,[.read (frame s+192) 8]),
   (b+260,[])]

def bindSocketTestPath : List (Fin 103) := [67, 68]
def bindSocketTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+268,[]),
   (b+272,[])]

def localNamePath : List (Fin 103) := [69, 70, 71, 72, 73, 74]
def localNameTrace (b : Word) (s : State) : List Observation :=
  [(b+276,[]),
   (b+280,[.write (frame s+192) 8]),
   (b+284,[]),
   (b+288,[]),
   (b+292,[]),
   (b+296,[])]

def localNameTestPath : List (Fin 103) := [76, 77]
def localNameTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+304,[]),
   (b+308,[])]

def addressPath : List (Fin 103) := [78, 79, 80, 81]
def addressTrace (b : Word) (_s : State) : List Observation :=
  [(b+312,[]),
   (b+316,[]),
   (b+320,[]),
   (b+324,[])]

def installPath : List (Fin 103) := [82, 83, 84, 85, 86, 87, 88, 89]
def installTrace (b : Word) (s : State) (slot : Word) : List Observation :=
  [(b+328,[.read (context s+96) 8]),
   (b+332,[.write (result s+8) 8]),
   (b+336,[]),
   (b+340,[]),
   (b+344,[.write (slot) 8]),
   (b+348,[]),
   (b+352,[.write (context s+96) 8]),
   (b+356,[])]

def openFailedPath : List (Fin 103) := [90, 91]
def openFailedTrace (b : Word) (_s : State) : List Observation :=
  [(b+360,[]),
   (b+364,[])]

def closeSocketPath : List (Fin 103) := [92, 93, 94]
def closeSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+368,[]),
   (b+372,[]),
   (b+376,[])]

def failurePath : List (Fin 103) := [96]
def failureTrace (b : Word) (s : State) : List Observation :=
  [(b+384,[.write (result s) 8])]

def okPath : List (Fin 103) := [97]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+388,[])]

def leavePath : List (Fin 103) := [98, 99, 100, 101, 102]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+392,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+396,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+400,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+404,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+408,[])]

end Libp2p.ShellBind.ARM64.Linux
