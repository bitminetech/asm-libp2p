import Models.ShellClockX86_64MacOSBoundary
namespace Libp2p.ShellClock.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def go0Path : List (Fin 33) := [0, 1, 2, 3]
def go0Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,4,none,none⟩,
   ⟨b+4,5,none,some ((frame s+32),8)⟩,
   ⟨b+9,5,none,none⟩,
   ⟨b+14,5,none,some ((link s),8)⟩]

def err0Path : List (Fin 33) := [4, 5, 30, 31, 32]
def err0Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+19,3,none,none⟩,
   ⟨b+22,2,none,none⟩,
   ⟨b+107,5,none,none⟩,
   ⟨b+112,4,none,none⟩,
   ⟨b+116,1,some (s.regs.rsp,8),none⟩]

def go1Path : List (Fin 33) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
def go1Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+19,3,none,none⟩,
   ⟨b+22,2,none,none⟩,
   ⟨b+24,5,some ((frame s+32),8),none⟩,
   ⟨b+29,2,none,none⟩,
   ⟨b+31,5,none,none⟩,
   ⟨b+36,3,none,none⟩,
   ⟨b+39,4,none,some ((entry s+40),8)⟩,
   ⟨b+43,2,none,none⟩,
   ⟨b+45,3,none,none⟩,
   ⟨b+48,3,none,some ((entry s),8)⟩,
   ⟨b+51,5,none,none⟩,
   ⟨b+56,5,none,some ((link s),8)⟩]

def err1Path : List (Fin 33) := [16, 17, 30, 31, 32]
def err1Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+61,3,none,none⟩,
   ⟨b+64,2,none,none⟩,
   ⟨b+107,5,none,none⟩,
   ⟨b+112,4,none,none⟩,
   ⟨b+116,1,some (s.regs.rsp,8),none⟩]

def go2Path : List (Fin 33) := [16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
def go2Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+61,3,none,none⟩,
   ⟨b+64,2,none,none⟩,
   ⟨b+66,5,some ((frame s+32),8),none⟩,
   ⟨b+71,2,none,none⟩,
   ⟨b+73,5,none,none⟩,
   ⟨b+78,3,none,none⟩,
   ⟨b+81,4,none,some ((entry s+48),8)⟩,
   ⟨b+85,4,none,none⟩,
   ⟨b+89,5,none,none⟩,
   ⟨b+94,5,none,some ((link s),8)⟩]

def err2Path : List (Fin 33) := [26, 27, 30, 31, 32]
def err2Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+99,2,none,none⟩,
   ⟨b+101,2,none,none⟩,
   ⟨b+107,5,none,none⟩,
   ⟨b+112,4,none,none⟩,
   ⟨b+116,1,some (s.regs.rsp,8),none⟩]

def okPath : List (Fin 33) := [26, 27, 28, 29, 31, 32]
def okTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+99,2,none,none⟩,
   ⟨b+101,2,none,none⟩,
   ⟨b+103,2,none,none⟩,
   ⟨b+105,2,none,none⟩,
   ⟨b+112,4,none,none⟩,
   ⟨b+116,1,some (s.regs.rsp,8),none⟩]

def args (s u : Cpu) (j : Nat) : Prop :=
  match j with
  | 0 => u.regs.rdi = 6
  | 1 => u.regs.rdi = 0
  | 2 => u.regs.rdi = (entry s+8) ∧ u.regs.rsi = 32
  | _ => False

def destination (s : Cpu) (j : Nat) := entry s + word ([0, 0, 8] : List Nat)[j]!
def extent (j : Nat) := ([0, 0, 32] : List Nat)[j]!
def touched (s : Cpu) (j : Nat) (p : Word) := Region (destination s j) (extent j) p

structure Ready (r : Rights) (b : Word) (s u : Cpu) (j : Nat) : Prop where
  atCall : u.rip = origin b j
  live : u.ms = none
  inputs : args s u j
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 5
  room : extent j ≠ 0 → r.write (destination s j) (extent j)
  back : ret u = resume b j
  returnRead : r.read u.regs.rsp 8
  extentOK : u.regs.rsp.toNat + 8 ≤ 2^64

def answer (s v : Cpu) (q : Samples) (j : Nat) : Prop :=
  match j with
  | 0 => v.regs.rax = q.first
  | 1 => v.regs.rax = q.second
  | 2 => v.regs.rax = q.entropy ∧ ((LowZero q.entropy) → (∀ j : Fin 32, v.mem.read (entry s+8+word j.val) = q.bytes j))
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

end Libp2p.ShellClock.X86_64.MacOS
