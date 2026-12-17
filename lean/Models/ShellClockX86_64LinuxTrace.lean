import Models.ShellClockX86_64LinuxBoundary
namespace Libp2p.ShellClock.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def go0Path : List (Fin 36) := [0, 1, 2, 3]
def go0Trace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+0,3,none,none⟩,
   ⟨b+3,5,none,none⟩,
   ⟨b+8,4,none,none⟩,
   ⟨b+12,5,none,none⟩]

def err0Path : List (Fin 36) := [4, 5, 34, 35]
def err0Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+19,3,none,none⟩,
   ⟨b+22,2,none,none⟩,
   ⟨b+121,5,none,none⟩,
   ⟨b+126,1,some (s.regs.rsp,8),none⟩]

def go1Path : List (Fin 36) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21]
def go1Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+19,3,none,none⟩,
   ⟨b+22,2,none,none⟩,
   ⟨b+24,4,some ((entry s+8),8),none⟩,
   ⟨b+28,5,none,none⟩,
   ⟨b+33,3,none,none⟩,
   ⟨b+36,3,none,none⟩,
   ⟨b+39,4,some ((entry s+16),8),none⟩,
   ⟨b+43,2,none,none⟩,
   ⟨b+45,5,none,none⟩,
   ⟨b+50,3,none,none⟩,
   ⟨b+53,3,none,none⟩,
   ⟨b+56,4,none,some ((entry s+40),8)⟩,
   ⟨b+60,2,none,none⟩,
   ⟨b+62,3,none,none⟩,
   ⟨b+65,3,none,some ((entry s),8)⟩,
   ⟨b+68,2,none,none⟩,
   ⟨b+70,4,none,none⟩,
   ⟨b+74,5,none,none⟩]

def err1Path : List (Fin 36) := [22, 23, 34, 35]
def err1Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+81,3,none,none⟩,
   ⟨b+84,2,none,none⟩,
   ⟨b+121,5,none,none⟩,
   ⟨b+126,1,some (s.regs.rsp,8),none⟩]

def go2Path : List (Fin 36) := [22, 23, 24, 25, 26, 27, 28, 29]
def go2Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+81,3,none,none⟩,
   ⟨b+84,2,none,none⟩,
   ⟨b+86,4,some ((entry s+8),8),none⟩,
   ⟨b+90,4,none,some ((entry s+48),8)⟩,
   ⟨b+94,4,none,none⟩,
   ⟨b+98,5,none,none⟩,
   ⟨b+103,2,none,none⟩,
   ⟨b+105,5,none,none⟩]

def err2Path : List (Fin 36) := [30, 31, 34, 35]
def err2Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+112,4,none,none⟩,
   ⟨b+116,2,none,none⟩,
   ⟨b+121,5,none,none⟩,
   ⟨b+126,1,some (s.regs.rsp,8),none⟩]

def okPath : List (Fin 36) := [30, 31, 32, 33]
def okTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+112,4,none,none⟩,
   ⟨b+116,2,none,none⟩,
   ⟨b+118,2,none,none⟩,
   ⟨b+120,1,some (s.regs.rsp,8),none⟩]

def args (s u : Cpu) (j : Nat) : Prop :=
  match j with
  | 0 => u.regs.rdi = 1 ∧ u.regs.rsi = (entry s+8) ∧ u.regs.rax = 228
  | 1 => u.regs.rdi = 0 ∧ u.regs.rsi = (entry s+8) ∧ u.regs.rax = 228
  | 2 => u.regs.rdi = (entry s+8) ∧ u.regs.rsi = 32 ∧ u.regs.rdx = 0 ∧ u.regs.rax = 318
  | _ => False

def destination (s : Cpu) (j : Nat) := entry s + word ([8, 8, 8] : List Nat)[j]!
def extent (j : Nat) := ([16, 16, 32] : List Nat)[j]!
def touched (s : Cpu) (j : Nat) (p : Word) := Region (destination s j) (extent j) p

structure Ready (r : Rights) (b : Word) (s u : Cpu) (j : Nat) : Prop where
  atCall : u.rip = origin b j
  live : u.ms = none
  inputs : args s u j
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 2
  room : extent j ≠ 0 → r.write (destination s j) (extent j)
  trap : ImageLoaded b u.mem ∧
    image[([17, 79, 110] : List Nat)[j]!]? = some 0x0f ∧
    image[([17, 79, 110] : List Nat)[j]!+1]? = some 0x05

def answer (s v : Cpu) (q : Samples) (j : Nat) : Prop :=
  match j with
  | 0 => v.regs.rax = q.first ∧ ((q.first = 0) → v.mem.readSize .q (entry s+8) = q.sec ∧ v.mem.readSize .q (entry s+16) = q.nano)
  | 1 => v.regs.rax = q.second ∧ ((q.second = 0) → v.mem.readSize .q (entry s+8) = q.realtime)
  | 2 => v.regs.rax = q.entropy ∧ ((q.entropy = 32) → (∀ j : Fin 32, v.mem.read (entry s+8+word j.val) = q.bytes j))
  | _ => False

/-- Synchronous, final OS response. No pending use or callback follows.
    A failed or short operation may have written any prefix of its destination. -/
structure Reply (s u v : Cpu) (q : Samples) (j : Nat) : Prop where
  live : v.ms = none
  next : v.rip = u.rip+2
  stack : v.regs.rsp = u.regs.rsp
  keep : Kept u v
  output : answer s v q j
  pointer : v.regs.r9 = u.regs.r9
  outside : ∀ p, ¬touched s j p → v.mem.read p = u.mem.read p

end Libp2p.ShellClock.X86_64.Linux
