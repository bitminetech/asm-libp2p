import Models.ShellCloseARM64LinuxBoundary
namespace Libp2p.ShellClose.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def enterPath : List (Fin 41) := [0, 1, 2, 3, 4, 5, 6, 7]
def enterTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[.write (context s+32) 8]),
   (b+16,[.write (context s+96) 8]),
   (b+20,[]),
   (b+24,[]),
   (b+28,[])]

def flatPath : List (Fin 41) := [8, 9, 10, 11, 12, 13, 14]
def flatTrace (b p : Word) : List Observation :=
  [(b+32,[.read (p) 8]),
   (b+36,[]),
   (b+40,[.write (p) 8]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[])]

def gapPath : List (Fin 41) := [8, 9, 10, 11, 12, 13, 14, 15, 16]
def gapTrace (b p : Word) : List Observation :=
  [(b+32,[.read (p) 8]),
   (b+36,[]),
   (b+40,[.write (p) 8]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[]),
   (b+64,[])]

def recordPath : List (Fin 41) := [8, 9, 10, 11, 17, 18]
def recordTrace (b p : Word) : List Observation :=
  [(b+32,[.read (p) 8]),
   (b+36,[]),
   (b+40,[.write (p) 8]),
   (b+44,[]),
   (b+68,[.write (p+16) 8]),
   (b+72,[])]

def checkPath : List (Fin 41) := [19, 20]
def checkTrace (b : Word) (_s : State) : List Observation :=
  [(b+76,[]),
   (b+80,[])]

def sendPath : List (Fin 41) := [21, 22, 23, 24]
def sendTrace (b : Word) (s : State) : List Observation :=
  [(b+84,[.write (frame s+24) 8]),
   (b+88,[.write (frame s+32) 8]),
   (b+92,[.write (frame s+40) 8]),
   (b+96,[])]

def reloadPath : List (Fin 41) := [26, 27, 28]
def reloadTrace (b : Word) (s : State) : List Observation :=
  [(b+104,[.read (frame s+24) 8]),
   (b+108,[.read (frame s+32) 8]),
   (b+112,[.read (frame s+40) 8])]

def tickPath : List (Fin 41) := [29, 30]
def tickTrace (b : Word) (_s : State) : List Observation :=
  [(b+116,[]),
   (b+120,[])]

def switchPath : List (Fin 41) := [31, 32, 33, 34, 35, 36, 37]
def switchTrace (b : Word) (s : State) : List Observation :=
  [(b+124,[.read (frame s+16) 8]),
   (b+128,[]),
   (b+132,[.read (context s+88) 8]),
   (b+136,[]),
   (b+140,[.read (context s+8) 8]),
   (b+144,[.read (context s+24) 8]),
   (b+148,[])]

def donePath : List (Fin 41) := [31, 32]
def doneTrace (b : Word) (s : State) : List Observation :=
  [(b+124,[.read (frame s+16) 8]),
   (b+128,[])]

def leavePath : List (Fin 41) := [38, 39, 40]
def leaveTrace (b : Word) (s : State) : List Observation :=
  [(b+152,[]),
   (b+156,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+160,[])]

structure CloseReady (b : Word) (fd : Word) (u : State) : Prop where
  sole : fd ≠ noneSocket
  pc : u.pc = api b
  live : u.status = .Running
  descriptor : u.readReg64 .x0 = fd
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 4 = true
  number : u.readReg64 (.gpr 8) = 57
  trap : (program b).fetchMem u.mem u.pc = some (.system false 0)

/-- A completed close consumes the exclusive non-lingering descriptor.
    No borrowed buffer is retained or accessed by this operation. -/
structure Reply (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.pc+4
  stack : v.sp = u.sp
  keep : Kept u v
  link : v.readReg64 .lr = u.readReg64 .lr
  memory : v.mem = u.mem

end Libp2p.ShellClose.ARM64.Linux
