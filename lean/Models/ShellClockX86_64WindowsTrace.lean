import Models.ShellClockX86_64WindowsBoundary
namespace Libp2p.ShellClock.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def go0Path : List (Fin 43) := [0, 1, 2, 3]
def go0Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,4,none,none⟩,
   ⟨b+4,5,none,some ((frame s+32),8)⟩,
   ⟨b+9,4,none,none⟩,
   ⟨b+13,5,none,some ((link s),8)⟩]

def err0Path : List (Fin 43) := [4, 5, 40, 41, 42]
def err0Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+18,2,none,none⟩,
   ⟨b+20,6,none,none⟩,
   ⟨b+158,5,none,none⟩,
   ⟨b+163,4,none,none⟩,
   ⟨b+167,1,some (s.regs.rsp,8),none⟩]

def go1Path : List (Fin 43) := [4, 5, 6, 7, 8]
def go1Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+18,2,none,none⟩,
   ⟨b+20,6,none,none⟩,
   ⟨b+26,5,some ((frame s+32),8),none⟩,
   ⟨b+31,4,none,none⟩,
   ⟨b+35,5,none,some ((link s),8)⟩]

def err1Path : List (Fin 43) := [9, 10, 40, 41, 42]
def err1Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+40,2,none,none⟩,
   ⟨b+42,2,none,none⟩,
   ⟨b+158,5,none,none⟩,
   ⟨b+163,4,none,none⟩,
   ⟨b+167,1,some (s.regs.rsp,8),none⟩]

def go2Path : List (Fin 43) := [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]
def go2Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+40,2,none,none⟩,
   ⟨b+42,2,none,none⟩,
   ⟨b+44,5,some ((frame s+32),8),none⟩,
   ⟨b+49,4,some ((entry s+8),8),none⟩,
   ⟨b+53,5,none,none⟩,
   ⟨b+58,3,none,none⟩,
   ⟨b+61,4,some ((entry s+16),8),none⟩,
   ⟨b+65,4,none,some ((entry s+40),8)⟩,
   ⟨b+69,2,none,none⟩,
   ⟨b+71,5,none,none⟩,
   ⟨b+76,3,none,none⟩,
   ⟨b+79,3,none,some ((entry s),8)⟩,
   ⟨b+82,4,none,none⟩,
   ⟨b+86,5,none,some ((link s),8)⟩]

def go3Path : List (Fin 43) := [23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35]
def go3Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+91,5,some ((frame s+32),8),none⟩,
   ⟨b+96,4,some ((entry s+8),8),none⟩,
   ⟨b+100,10,none,none⟩,
   ⟨b+110,3,none,none⟩,
   ⟨b+113,2,none,none⟩,
   ⟨b+115,5,none,none⟩,
   ⟨b+120,3,none,none⟩,
   ⟨b+123,4,none,some ((entry s+48),8)⟩,
   ⟨b+127,2,none,none⟩,
   ⟨b+129,4,none,none⟩,
   ⟨b+133,6,none,none⟩,
   ⟨b+139,6,none,none⟩,
   ⟨b+145,5,none,some ((link s),8)⟩]

def err3Path : List (Fin 43) := [36, 37, 40, 41, 42]
def err3Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+150,2,none,none⟩,
   ⟨b+152,2,none,none⟩,
   ⟨b+158,5,none,none⟩,
   ⟨b+163,4,none,none⟩,
   ⟨b+167,1,some (s.regs.rsp,8),none⟩]

def okPath : List (Fin 43) := [36, 37, 38, 39, 41, 42]
def okTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+150,2,none,none⟩,
   ⟨b+152,2,none,none⟩,
   ⟨b+154,2,none,none⟩,
   ⟨b+156,2,none,none⟩,
   ⟨b+163,4,none,none⟩,
   ⟨b+167,1,some (s.regs.rsp,8),none⟩]

def args (s u : Cpu) (j : Nat) : Prop :=
  match j with
  | 0 => u.regs.rcx = (entry s+8)
  | 1 => u.regs.rcx = (entry s+16)
  | 2 => u.regs.rcx = (entry s+8)
  | 3 => u.regs.rcx = 0 ∧ u.regs.rdx = (entry s+8) ∧ u.regs.r8 = 32 ∧ u.regs.r9 = 2
  | _ => False

def destination (s : Cpu) (j : Nat) := entry s + word ([8, 16, 8, 8] : List Nat)[j]!
def extent (j : Nat) := ([8, 8, 8, 32] : List Nat)[j]!
def touched (s : Cpu) (j : Nat) (p : Word) := Region (destination s j) (extent j) p ∨ Region (frame s) 32 p

structure Ready (r : Rights) (b : Word) (s u : Cpu) (j : Nat) : Prop where
  atCall : u.rip = origin b j
  live : u.ms = none
  inputs : args s u j
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 6
  room : extent j ≠ 0 → r.write (destination s j) (extent j)
  back : ret u = resume b j
  returnRead : r.read u.regs.rsp 8
  extentOK : u.regs.rsp.toNat + 40 ≤ 2^64
  home : r.write (u.regs.rsp+8) 32

def answer (s v : Cpu) (q : Samples) (j : Nat) : Prop :=
  match j with
  | 0 => v.regs.rax = q.first ∧ ((¬LowZero q.first) → v.mem.readSize .q (entry s+8) = q.sec)
  | 1 => v.regs.rax = q.second ∧ ((¬LowZero q.second) → v.mem.readSize .q (entry s+16) = q.nano)
  | 2 => v.mem.readSize .q (entry s+8) = q.realtime
  | 3 => v.regs.rax = q.entropy ∧ ((LowZero q.entropy) → (∀ j : Fin 32, v.mem.read (entry s+8+word j.val) = q.bytes j))
  | _ => False

/-- Synchronous, final OS response. No pending use or callback follows.
    A failed or short operation may have written any prefix of its destination. -/
structure Reply (s u v : Cpu) (q : Samples) (j : Nat) : Prop where
  live : v.ms = none
  next : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  output : answer s v q j
  outside : ∀ p, ¬touched s j p → v.mem.read p = u.mem.read p

end Libp2p.ShellClock.X86_64.Windows
