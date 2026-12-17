import Models.ShellClockARM64MacOSBoundary
namespace Libp2p.ShellClock.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def go0Path : List (Fin 29) := [0, 1, 2, 3, 4]
def go0Trace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[]),
   (b+16,[])]

def err0Path : List (Fin 29) := [5, 26, 27, 28]
def err0Trace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),
   (b+104,[]),
   (b+108,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+112,[])]

def go1Path : List (Fin 29) := [5, 6, 7, 8, 9, 10, 11, 12, 13]
def go1Trace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),
   (b+24,[.read (frame s+16) 8]),
   (b+28,[]),
   (b+32,[]),
   (b+36,[.write (entry s+40) 8]),
   (b+40,[]),
   (b+44,[.write (entry s) 8]),
   (b+48,[]),
   (b+52,[])]

def err1Path : List (Fin 29) := [14, 26, 27, 28]
def err1Trace (b : Word) (s : State) : List Observation :=
  [(b+56,[]),
   (b+104,[]),
   (b+108,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+112,[])]

def go2Path : List (Fin 29) := [14, 15, 16, 17, 18, 19, 20, 21, 22]
def go2Trace (b : Word) (s : State) : List Observation :=
  [(b+56,[]),
   (b+60,[.read (frame s+16) 8]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[]),
   (b+76,[.write (entry s+48) 8]),
   (b+80,[]),
   (b+84,[]),
   (b+88,[])]

def err2Path : List (Fin 29) := [23, 26, 27, 28]
def err2Trace (b : Word) (s : State) : List Observation :=
  [(b+92,[]),
   (b+104,[]),
   (b+108,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+112,[])]

def okPath : List (Fin 29) := [23, 24, 25, 27, 28]
def okTrace (b : Word) (s : State) : List Observation :=
  [(b+92,[]),
   (b+96,[]),
   (b+100,[]),
   (b+108,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+112,[])]

def args (s u : State) (j : Nat) : Prop :=
  match j with
  | 0 => u.readReg64 .x0 = 6
  | 1 => u.readReg64 .x0 = 0
  | 2 => u.readReg64 .x0 = (entry s+8) ∧ u.readReg64 .x1 = 32
  | _ => False

def destination (s : State) (j : Nat) := entry s + word ([0, 0, 8] : List Nat)[j]!
def extent (j : Nat) := ([0, 0, 32] : List Nat)[j]!
def touched (s : State) (j : Nat) (p : Word) := Contains (destination s j) (extent j) p

structure Ready (b : Word) (s u : State) (j : Nat) : Prop where
  atCall : u.pc = origin b j
  live : u.status = .Running
  inputs : args s u j
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 4 = true
  room : extent j ≠ 0 → u.mem.canWrite (destination s j) (extent j) = true
  back : u.readReg64 .lr = resume b j

def answer (s v : State) (q : Samples) (j : Nat) : Prop :=
  match j with
  | 0 => v.readReg64 .x0 = q.first
  | 1 => v.readReg64 .x0 = q.second
  | 2 => v.readReg64 .x0 = q.entropy ∧ ((LowZero q.entropy) → (∀ j : Fin 32, v.mem.read8 (entry s+8+word j.val) = q.bytes j))
  | _ => False

/-- Synchronous, final OS response. No pending use or callback follows.
    A failed or short operation may have written any prefix of its destination. -/
structure Reply (s u v : State) (q : Samples) (j : Nat) : Prop where
  live : v.status = .Running
  next : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  output : answer s v q j
  perms : ∀ a, v.mem.perm a = u.mem.perm a
  readable : ∀ a k, u.mem.canRead a k = true → v.mem.canRead a k = true
  writable : ∀ a k, v.mem.canWrite a k = u.mem.canWrite a k
  outside : ∀ p, ¬touched s j p → v.mem.cells p = u.mem.cells p

end Libp2p.ShellClock.ARM64.MacOS
