import Models.ShellClockARM64WindowsBoundary
namespace Libp2p.ShellClock.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def go0Path : List (Fin 49) := [0, 1, 2, 3, 4]
def go0Trace (b : Word) (s : State) : List Observation :=
  [(b+0,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[]),
   (b+16,[])]

def err0Path : List (Fin 49) := [5, 46, 47, 48]
def err0Trace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),
   (b+184,[]),
   (b+188,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+192,[])]

def go1Path : List (Fin 49) := [5, 6, 7, 8]
def go1Trace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),
   (b+24,[.read (frame s+16) 8]),
   (b+28,[]),
   (b+32,[])]

def err1Path : List (Fin 49) := [9, 46, 47, 48]
def err1Trace (b : Word) (s : State) : List Observation :=
  [(b+36,[]),
   (b+184,[]),
   (b+188,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+192,[])]

def go2Path : List (Fin 49) := [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26]
def go2Trace (b : Word) (s : State) : List Observation :=
  [(b+36,[]),
   (b+40,[.read (frame s+16) 8]),
   (b+44,[.read (entry s+8) 8]),
   (b+48,[.read (entry s+16) 8]),
   (b+52,[]),
   (b+56,[]),
   (b+60,[]),
   (b+64,[]),
   (b+68,[]),
   (b+72,[]),
   (b+76,[]),
   (b+80,[]),
   (b+84,[.write (entry s+40) 8]),
   (b+88,[]),
   (b+92,[]),
   (b+96,[.write (entry s) 8]),
   (b+100,[]),
   (b+104,[])]

def go3Path : List (Fin 49) := [27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42]
def go3Trace (b : Word) (s : State) : List Observation :=
  [(b+108,[.read (frame s+16) 8]),
   (b+112,[.read (entry s+8) 8]),
   (b+116,[]),
   (b+120,[]),
   (b+124,[]),
   (b+128,[]),
   (b+132,[]),
   (b+136,[]),
   (b+140,[]),
   (b+144,[]),
   (b+148,[.write (entry s+48) 8]),
   (b+152,[]),
   (b+156,[]),
   (b+160,[]),
   (b+164,[]),
   (b+168,[])]

def err3Path : List (Fin 49) := [43, 46, 47, 48]
def err3Trace (b : Word) (s : State) : List Observation :=
  [(b+172,[]),
   (b+184,[]),
   (b+188,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+192,[])]

def okPath : List (Fin 49) := [43, 44, 45, 47, 48]
def okTrace (b : Word) (s : State) : List Observation :=
  [(b+172,[]),
   (b+176,[]),
   (b+180,[]),
   (b+188,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+192,[])]

def args (s u : State) (j : Nat) : Prop :=
  match j with
  | 0 => u.readReg64 .x0 = (entry s+8)
  | 1 => u.readReg64 .x0 = (entry s+16)
  | 2 => u.readReg64 .x0 = (entry s+8)
  | 3 => u.readReg64 .x0 = 0 ∧ u.readReg64 .x1 = (entry s+8) ∧ u.readReg64 (.gpr 2) = 32 ∧ u.readReg64 (.gpr 3) = 2
  | _ => False

def destination (s : State) (j : Nat) := entry s + word ([8, 16, 8, 8] : List Nat)[j]!
def extent (j : Nat) := ([8, 8, 8, 32] : List Nat)[j]!
def touched (s : State) (j : Nat) (p : Word) := Contains (destination s j) (extent j) p

structure Ready (b : Word) (s u : State) (j : Nat) : Prop where
  atCall : u.pc = origin b j
  live : u.status = .Running
  inputs : args s u j
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 12 = true
  room : extent j ≠ 0 → u.mem.canWrite (destination s j) (extent j) = true
  back : u.readReg64 .lr = resume b j

def answer (s v : State) (q : Samples) (j : Nat) : Prop :=
  match j with
  | 0 => v.readReg64 .x0 = q.first ∧ ((¬LowZero q.first) → v.mem.read64 (entry s+8) = q.sec)
  | 1 => v.readReg64 .x0 = q.second ∧ ((¬LowZero q.second) → v.mem.read64 (entry s+16) = q.nano)
  | 2 => v.mem.read64 (entry s+8) = q.realtime
  | 3 => v.readReg64 .x0 = q.entropy ∧ ((LowZero q.entropy) → (∀ j : Fin 32, v.mem.read8 (entry s+8+word j.val) = q.bytes j))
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

end Libp2p.ShellClock.ARM64.Windows
