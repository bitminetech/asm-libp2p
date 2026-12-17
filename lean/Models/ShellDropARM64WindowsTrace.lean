import Models.ShellDropARM64WindowsBoundary
namespace Libp2p.ShellDrop.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open ShellConnEvent

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def checkPath : List (Fin 32) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def checkTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.read (events s) 8]),
   (b+12,[.read (events s+8) 8]),
   (b+16,[.read (events s+16) 8]),
   (b+20,[]),
   (b+24,[]),
   (b+28,[]),
   (b+32,[]),
   (b+36,[])]

def takePath : List (Fin 32) := [10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
def takeTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+40,[.read (entry s+8) 8]),
   (b+44,[.read (errorPtr s) 8]),
   (b+48,[.read (entry s) 8]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[.write (events s+16) 8]),
   (b+64,[.write (dest (events s) q) 8]),
   (b+68,[]),
   (b+72,[.write (dest (events s) q+8) 8]),
   (b+76,[.write (dest (events s) q+16) 8]),
   (b+80,[.write (dest (events s) q+24) 8]),
   (b+84,[]),
   (b+88,[.write (entry s) 8]),
   (b+92,[.write (entry s+16) 8]),
   (b+96,[.write (entry s+24) 8]),
   (b+100,[]),
   (b+104,[])]

def denyPath : List (Fin 32) := [29, 30, 31]
def denyTrace (b : Word) (s : State) : List Observation :=
  [(b+116,[]),
   (b+120,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+124,[])]

def donePath : List (Fin 32) := [27, 28, 30, 31]
def doneTrace (b : Word) (s : State) : List Observation :=
  [(b+108,[]),
   (b+112,[]),
   (b+120,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+124,[])]

def saved (s : State) :=
  (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s+8) (s.readReg64 .lr)

def result (s : State) (q : Request) := commit Memory.write64 (entry s) (events s) q (saved s)

def FinalMemory (s : State) (q : Request) (m : Memory) := m = result s q

structure CloseReady (b : Word) (l : Lease) (u : State) : Prop where
  sole : Eligible l
  pc : u.pc = api b
  live : u.status = .Running
  descriptor : u.readReg64 .x0 = l.socket
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 12 = true
  resume : u.readReg64 .lr = resume b

/-- A completed close consumes the exclusive non-lingering descriptor.
    No borrowed buffer is retained or accessed by this operation. -/
structure Reply (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  memory : v.mem = u.mem

end Libp2p.ShellDrop.ARM64.Windows
