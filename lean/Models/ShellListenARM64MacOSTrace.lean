import Models.ShellListenARM64MacOSBoundary
namespace Libp2p.ShellListen.ARM64.MacOS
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

def openSocketPath : List (Fin 99) := [20, 21, 22, 23, 24, 25, 26, 27, 28, 29]
def openSocketTrace (b : Word) (s : State) : List Observation :=
  [(b+80,[]),
   (b+84,[.write (frame s+96) 8]),
   (b+88,[]),
   (b+92,[]),
   (b+96,[.write (frame s+104) 8,.write (frame s+112) 8]),
   (b+100,[]),
   (b+104,[]),
   (b+108,[.write (frame s+120) 8,.write (frame s+128) 8]),
   (b+112,[]),
   (b+116,[])]

def openedPath : List (Fin 99) := [30, 31, 32]
def openedTrace (b : Word) (s : State) : List Observation :=
  [(b+120,[.read (frame s+96) 8]),
   (b+124,[]),
   (b+128,[])]

def keepSocketPath : List (Fin 99) := [33]
def keepSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+132,[])]

def listenOptPath : List (Fin 99) := [34, 35, 36, 37, 38, 39, 40, 41]
def listenOptTrace (b : Word) (s : State) : List Observation :=
  [(b+136,[]),
   (b+140,[]),
   (b+144,[]),
   (b+148,[]),
   (b+152,[.write (frame s+200) 8]),
   (b+156,[]),
   (b+160,[]),
   (b+164,[])]

def v6TestPath : List (Fin 99) := [42, 43]
def v6TestTrace (b : Word) (_s : State) : List Observation :=
  [(b+168,[]),
   (b+172,[])]

def v6Path : List (Fin 99) := [44, 45, 46, 47, 48, 49, 50, 51]
def v6Trace (b : Word) (s : State) : List Observation :=
  [(b+176,[]),
   (b+180,[]),
   (b+184,[]),
   (b+188,[]),
   (b+192,[.write (frame s+200) 8]),
   (b+196,[]),
   (b+200,[]),
   (b+204,[])]

def sockaddrPath : List (Fin 99) := [52, 53, 54, 55]
def sockaddrTrace (b : Word) (_s : State) : List Observation :=
  [(b+208,[]),
   (b+212,[]),
   (b+216,[]),
   (b+220,[])]

def bindSocketPath : List (Fin 99) := [56, 57, 58, 59]
def bindSocketTrace (b : Word) (s : State) : List Observation :=
  [(b+224,[]),
   (b+228,[]),
   (b+232,[.read (frame s+192) 8]),
   (b+236,[])]

def bindSocketTestPath : List (Fin 99) := [60, 61]
def bindSocketTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+240,[]),
   (b+244,[])]

def listenSocketPath : List (Fin 99) := [62, 63, 64]
def listenSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+248,[]),
   (b+252,[]),
   (b+256,[])]

def listenSocketTestPath : List (Fin 99) := [65, 66]
def listenSocketTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+260,[]),
   (b+264,[])]

def localNamePath : List (Fin 99) := [67, 68, 69, 70, 71, 72]
def localNameTrace (b : Word) (s : State) : List Observation :=
  [(b+268,[]),
   (b+272,[.write (frame s+192) 8]),
   (b+276,[]),
   (b+280,[]),
   (b+284,[]),
   (b+288,[])]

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

def lastErrorPath : List (Fin 99) := [88]
def lastErrorTrace (b : Word) (_s : State) : List Observation :=
  [(b+352,[])]

def closeSocketPath : List (Fin 99) := [89, 90, 91]
def closeSocketTrace (b : Word) (_s : State) (tls : Word) : List Observation :=
  [(b+356,[.read (tls) 4]),
   (b+360,[]),
   (b+364,[])]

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

end Libp2p.ShellListen.ARM64.MacOS
