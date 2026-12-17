import Models.ShellDropARM64LinuxBoundary
namespace Libp2p.ShellDrop.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)
open ShellConnEvent

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def checkPath : List (Fin 30) := [0, 1, 2, 3, 4, 5, 6, 7]
def checkTrace (b : Word) (s : State) : List Observation :=
  [(b+0,[.read (events s) 8]),
   (b+4,[.read (events s+8) 8]),
   (b+8,[.read (events s+16) 8]),
   (b+12,[]),
   (b+16,[]),
   (b+20,[]),
   (b+24,[]),
   (b+28,[])]

def takePath : List (Fin 30) := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
def takeTrace (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+32,[.read (entry s+8) 8]),
   (b+36,[.read (errorPtr s) 8]),
   (b+40,[.read (entry s) 8]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[.write (events s+16) 8]),
   (b+56,[.write (dest (events s) q) 8]),
   (b+60,[]),
   (b+64,[.write (dest (events s) q+8) 8]),
   (b+68,[.write (dest (events s) q+16) 8]),
   (b+72,[.write (dest (events s) q+24) 8]),
   (b+76,[]),
   (b+80,[.write (entry s) 8]),
   (b+84,[.write (entry s+16) 8]),
   (b+88,[.write (entry s+24) 8]),
   (b+92,[]),
   (b+96,[])]

def denyPath : List (Fin 30) := [28, 29]
def denyTrace (b : Word) (_s : State) : List Observation :=
  [(b+112,[]),
   (b+116,[])]

def donePath : List (Fin 30) := [26, 27]
def doneTrace (b : Word) (_s : State) : List Observation :=
  [(b+104,[]),
   (b+108,[])]

def result (s : State) (q : Request) := commit Memory.write64 (entry s) (events s) q (s.mem)

def FinalMemory (s : State) (q : Request) (m : Memory) := m = result s q

structure CloseReady (b : Word) (l : Lease) (u : State) : Prop where
  sole : Eligible l
  pc : u.pc = api b
  live : u.status = .Running
  descriptor : u.readReg64 .x0 = l.socket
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

end Libp2p.ShellDrop.ARM64.Linux
