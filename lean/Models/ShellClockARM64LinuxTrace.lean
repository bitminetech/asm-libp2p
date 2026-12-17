import Models.ShellClockARM64LinuxBoundary
namespace Libp2p.ShellClock.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def Single (b : Word) (x : State) (trace : List Observation) (u : State) :=
  Segment b x trace u ∧ ∀ w, Segment b x trace w → w = u

def go0Path : List (Fin 36) := [0, 1, 2, 3]
def go0Trace (b : Word) (_s : State) : List Observation :=
  [(b+0,[]),
   (b+4,[]),
   (b+8,[]),
   (b+12,[])]

def err0Path : List (Fin 36) := [5, 34, 35]
def err0Trace (b : Word) (_s : State) : List Observation :=
  [(b+20,[]),
   (b+136,[]),
   (b+140,[])]

def go1Path : List (Fin 36) := [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def go1Trace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),
   (b+24,[.read (entry s+8) 8]),
   (b+28,[.read (entry s+16) 8]),
   (b+32,[]),
   (b+36,[]),
   (b+40,[]),
   (b+44,[]),
   (b+48,[]),
   (b+52,[]),
   (b+56,[.write (entry s+40) 8]),
   (b+60,[]),
   (b+64,[.write (entry s) 8]),
   (b+68,[]),
   (b+72,[]),
   (b+76,[])]

def err1Path : List (Fin 36) := [21, 34, 35]
def err1Trace (b : Word) (_s : State) : List Observation :=
  [(b+84,[]),
   (b+136,[]),
   (b+140,[])]

def go2Path : List (Fin 36) := [21, 22, 23, 24, 25, 26, 27]
def go2Trace (b : Word) (s : State) : List Observation :=
  [(b+84,[]),
   (b+88,[.read (entry s+8) 8]),
   (b+92,[.write (entry s+48) 8]),
   (b+96,[]),
   (b+100,[]),
   (b+104,[]),
   (b+108,[])]

def err2Path : List (Fin 36) := [29, 30, 31, 34, 35]
def err2Trace (b : Word) (_s : State) : List Observation :=
  [(b+116,[]),
   (b+120,[]),
   (b+124,[]),
   (b+136,[]),
   (b+140,[])]

def okPath : List (Fin 36) := [29, 30, 31, 32, 33]
def okTrace (b : Word) (_s : State) : List Observation :=
  [(b+116,[]),
   (b+120,[]),
   (b+124,[]),
   (b+128,[]),
   (b+132,[])]

def args (s u : State) (j : Nat) : Prop :=
  match j with
  | 0 => u.readReg64 .x0 = 1 ∧ u.readReg64 .x1 = (entry s+8) ∧ u.readReg64 (.gpr 8) = 113
  | 1 => u.readReg64 .x0 = 0 ∧ u.readReg64 .x1 = (entry s+8) ∧ u.readReg64 (.gpr 8) = 113
  | 2 => u.readReg64 .x0 = (entry s+8) ∧ u.readReg64 .x1 = 32 ∧ u.readReg64 (.gpr 2) = 0 ∧ u.readReg64 (.gpr 8) = 278
  | _ => False

def destination (s : State) (j : Nat) := entry s + word ([8, 8, 8] : List Nat)[j]!
def extent (j : Nat) := ([16, 16, 32] : List Nat)[j]!
def touched (s : State) (j : Nat) (p : Word) := Contains (destination s j) (extent j) p

structure Ready (b : Word) (s u : State) (j : Nat) : Prop where
  atCall : u.pc = origin b j
  live : u.status = .Running
  inputs : args s u j
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 4 = true
  room : extent j ≠ 0 → u.mem.canWrite (destination s j) (extent j) = true
  trap : (program b).fetchMem u.mem u.pc = some (.system false 0)

def answer (s v : State) (q : Samples) (j : Nat) : Prop :=
  match j with
  | 0 => v.readReg64 .x0 = q.first ∧ ((q.first = 0) → v.mem.read64 (entry s+8) = q.sec ∧ v.mem.read64 (entry s+16) = q.nano)
  | 1 => v.readReg64 .x0 = q.second ∧ ((q.second = 0) → v.mem.read64 (entry s+8) = q.realtime)
  | 2 => v.readReg64 .x0 = q.entropy ∧ ((q.entropy = 32) → (∀ j : Fin 32, v.mem.read8 (entry s+8+word j.val) = q.bytes j))
  | _ => False

/-- Synchronous, final OS response. No pending use or callback follows.
    A failed or short operation may have written any prefix of its destination. -/
structure Reply (s u v : State) (q : Samples) (j : Nat) : Prop where
  live : v.status = .Running
  next : v.pc = u.pc+4
  stack : v.sp = u.sp
  keep : Kept u v
  output : answer s v q j
  link : v.readReg64 .lr = u.readReg64 .lr
  pointer : v.readReg64 (.gpr 6) = u.readReg64 (.gpr 6)
  perms : ∀ a, v.mem.perm a = u.mem.perm a
  readable : ∀ a k, u.mem.canRead a k = true → v.mem.canRead a k = true
  writable : ∀ a k, v.mem.canWrite a k = u.mem.canWrite a k
  outside : ∀ p, ¬touched s j p → v.mem.cells p = u.mem.cells p

end Libp2p.ShellClock.ARM64.Linux
