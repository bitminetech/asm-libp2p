import Models.ShellListenARM64WindowsBoundary
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def savePath : List (Fin 93) := [0, 1, 2, 3, 4, 5, 6]
def saveTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8,.write (frame s+24) 8]),
   (b+12,[.write (frame s+32) 8,.write (frame s+40) 8]),
   (b+16,[.write (frame s+48) 8,.write (frame s+56) 8]),
   (b+20,[]),
   (b+24,[])]

def resultPtrPath : List (Fin 93) := [7]
def resultPtrTrace (b : Word) (_s : State) : List Observation :=
  [(b+28,[])]

def clearPath : List (Fin 93) := [8, 9, 10]
def clearTrace (b : Word) (s : State) : List Observation :=
  [(b+32,[.write (result s) 8,.write (result s+8) 8]),
   (b+36,[.write (result s+16) 8,.write (result s+24) 8]),
   (b+40,[.write (result s+32) 8])]

def capacityPath : List (Fin 93) := [11, 12, 13, 14]
def capacityTrace (b : Word) (s : State) : List Observation :=
  [(b+44,[.read (context s+32) 8]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[])]

def familyTestPath : List (Fin 93) := [15, 16, 17, 18]
def familyTestTrace (b : Word) (s : State) : List Observation :=
  [(b+60,[.read (input s) 8]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[])]

def ipv6Path : List (Fin 93) := [19]
def ipv6Trace (b : Word) (_s : State) : List Observation :=
  [(b+76,[])]

def openSocketPath : List (Fin 93) := [20, 21, 22, 23]
def openSocketTrace (b : Word) (s : State) : List Observation :=
  [(b+80,[]),
   (b+84,[.write (frame s+96) 8]),
   (b+88,[]),
   (b+92,[])]

def openedPath : List (Fin 93) := [24, 25, 26]
def openedTrace (b : Word) (s : State) : List Observation :=
  [(b+96,[.read (frame s+96) 8]),
   (b+100,[]),
   (b+104,[])]

def keepSocketPath : List (Fin 93) := [27]
def keepSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+108,[])]

def listenOptPath : List (Fin 93) := [28, 29, 30, 31, 32, 33, 34, 35]
def listenOptTrace (b : Word) (s : State) : List Observation :=
  [(b+112,[]),
   (b+116,[]),
   (b+120,[]),
   (b+124,[]),
   (b+128,[.write (frame s+200) 8]),
   (b+132,[]),
   (b+136,[]),
   (b+140,[])]

def v6TestPath : List (Fin 93) := [36, 37]
def v6TestTrace (b : Word) (_s : State) : List Observation :=
  [(b+144,[]),
   (b+148,[])]

def v6Path : List (Fin 93) := [38, 39, 40, 41, 42, 43, 44, 45]
def v6Trace (b : Word) (s : State) : List Observation :=
  [(b+152,[]),
   (b+156,[]),
   (b+160,[]),
   (b+164,[]),
   (b+168,[.write (frame s+200) 8]),
   (b+172,[]),
   (b+176,[]),
   (b+180,[])]

def sockaddrPath : List (Fin 93) := [46, 47, 48, 49]
def sockaddrTrace (b : Word) (_s : State) : List Observation :=
  [(b+184,[]),
   (b+188,[]),
   (b+192,[]),
   (b+196,[])]

def bindSocketPath : List (Fin 93) := [50, 51, 52, 53]
def bindSocketTrace (b : Word) (s : State) : List Observation :=
  [(b+200,[]),
   (b+204,[]),
   (b+208,[.read (frame s+192) 8]),
   (b+212,[])]

def bindSocketTestPath : List (Fin 93) := [54, 55]
def bindSocketTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+216,[]),
   (b+220,[])]

def listenSocketPath : List (Fin 93) := [56, 57, 58]
def listenSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+224,[]),
   (b+228,[]),
   (b+232,[])]

def listenSocketTestPath : List (Fin 93) := [59, 60]
def listenSocketTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+236,[]),
   (b+240,[])]

def localNamePath : List (Fin 93) := [61, 62, 63, 64, 65, 66]
def localNameTrace (b : Word) (s : State) : List Observation :=
  [(b+244,[]),
   (b+248,[.write (frame s+192) 8]),
   (b+252,[]),
   (b+256,[]),
   (b+260,[]),
   (b+264,[])]

def localNameTestPath : List (Fin 93) := [67, 68]
def localNameTestTrace (b : Word) (_s : State) : List Observation :=
  [(b+268,[]),
   (b+272,[])]

def addressPath : List (Fin 93) := [69, 70, 71, 72]
def addressTrace (b : Word) (_s : State) : List Observation :=
  [(b+276,[]),
   (b+280,[]),
   (b+284,[]),
   (b+288,[])]

def installPath : List (Fin 93) := [73, 74, 75, 76, 77, 78, 79]
def installTrace (b : Word) (s : State) (slot : Word) : List Observation :=
  [(b+292,[.read (context s+32) 8]),
   (b+296,[]),
   (b+300,[]),
   (b+304,[.write (slot) 8]),
   (b+308,[]),
   (b+312,[.write (context s+32) 8]),
   (b+316,[])]

def openFailedPath : List (Fin 93) := [80, 81]
def openFailedTrace (b : Word) (_s : State) : List Observation :=
  [(b+320,[]),
   (b+324,[])]

def lastErrorPath : List (Fin 93) := [82]
def lastErrorTrace (b : Word) (_s : State) : List Observation :=
  [(b+328,[])]

def closeSocketPath : List (Fin 93) := [83, 84, 85]
def closeSocketTrace (b : Word) (_s : State) : List Observation :=
  [(b+332,[]),
   (b+336,[]),
   (b+340,[])]

def failurePath : List (Fin 93) := [86]
def failureTrace (b : Word) (s : State) : List Observation :=
  [(b+344,[.write (result s) 8])]

def okPath : List (Fin 93) := [87]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+348,[])]

def leavePath : List (Fin 93) := [88, 89, 90, 91, 92]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+352,[.read (frame s+48) 8,.read (frame s+56) 8]),
   (b+356,[.read (frame s+32) 8,.read (frame s+40) 8]),
   (b+360,[.read (frame s+16) 8,.read (frame s+24) 8]),
   (b+364,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+368,[])]

end Libp2p.ShellListen.ARM64.Windows
