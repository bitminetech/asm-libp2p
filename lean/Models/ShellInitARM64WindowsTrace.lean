import Models.ShellInitARM64WindowsBoundary
namespace Libp2p.ShellInit.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def enterPath : List (Fin 43) := [0, 1, 2, 3, 4]
def enterTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[]),
   (b+16,[])]

def rejectPath : List (Fin 43) := [5]
def rejectTrace (b : Word) (_s : State) : List Observation :=
  [(b+20,[])]

def smallPath : List (Fin 43) := [5, 6, 7, 8, 9, 10, 11]
def smallTrace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),
   (b+24,[]),
   (b+28,[.read (frame s+16) 8]),
   (b+32,[.read (context s) 8]),
   (b+36,[.read (layout s) 8]),
   (b+40,[]),
   (b+44,[])]

def beginFillPath : List (Fin 43) := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
def beginFillTrace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),
   (b+24,[]),
   (b+28,[.read (frame s+16) 8]),
   (b+32,[.read (context s) 8]),
   (b+36,[.read (layout s) 8]),
   (b+40,[]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[])]

def slotPath : List (Fin 43) := [15, 16, 17, 18]
def slotTrace (b p : Word) : List Observation :=
  [(b+60,[.write (p) 8]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[])]

def fixedPath : List (Fin 43) := [19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
def fixedTrace (b : Word) (s : State) : List Observation :=
  [(b+76,[.read (layout s+8) 8]),
   (b+80,[.read (layout s+16) 8]),
   (b+84,[.read (layout s+24) 8]),
   (b+88,[.read (layout s+32) 8]),
   (b+92,[.read (layout s+40) 8]),
   (b+96,[.write (context s+8) 8]),
   (b+100,[.write (context s+16) 8]),
   (b+104,[.write (context s+24) 8]),
   (b+108,[.write (context s+32) 8]),
   (b+112,[.write (context s+80) 8]),
   (b+116,[.write (context s+88) 8]),
   (b+120,[.write (context s+96) 8]),
   (b+124,[])]

def recordPath : List (Fin 43) := [32, 33, 34, 35, 36, 37]
def recordTrace (b p : Word) : List Observation :=
  [(b+128,[.write (p) 8]),
   (b+132,[.write (p+16) 8]),
   (b+136,[.write (p+24) 8]),
   (b+140,[]),
   (b+144,[]),
   (b+148,[])]

def readyPath : List (Fin 43) := [38, 39, 40]
def readyTrace (b : Word) (s : State) : List Observation :=
  [(b+152,[.write (context s+72) 8]),
   (b+156,[]),
   (b+160,[])]

def leavePath : List (Fin 43) := [41, 42]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+164,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+168,[])]


def fillTrace (b : Word) (s : State) : List Observation :=
  beginFillTrace b s ++ (events (slotTrace b) 8 28 (context s+40) ++
   (fixedTrace b s ++ (events (recordTrace b) (ShellLayout.stride (params s)) (params s).capacity.toNat
       (context s+ShellLayout.entriesOffset (params s)) ++ readyTrace b s)))

end Libp2p.ShellInit.ARM64.Windows
