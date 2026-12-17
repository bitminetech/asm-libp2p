import Models.ShellCloseX86_64WindowsBoundary
namespace Libp2p.ShellClose.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def enterPath : List (Fin 42) := [0, 1, 2, 3, 4, 5, 6]
def enterTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,4,none,none⟩,
   ⟨b+4,5,none,some ((frame s+32),8)⟩,
   ⟨b+9,8,none,some ((context s+32),8)⟩,
   ⟨b+17,8,none,some ((context s+96),8)⟩,
   ⟨b+25,4,none,none⟩,
   ⟨b+29,5,none,none⟩,
   ⟨b+34,2,none,none⟩]

def flatPath : List (Fin 42) := [7, 8, 9, 10, 11, 12, 13]
def flatTrace (b p : Word) : List Observation :=
  [⟨b+36,3,some ((p),8),none⟩,
   ⟨b+39,7,none,some ((p),8)⟩,
   ⟨b+46,4,none,none⟩,
   ⟨b+50,2,none,none⟩,
   ⟨b+52,4,none,none⟩,
   ⟨b+56,4,none,none⟩,
   ⟨b+60,2,none,none⟩]

def gapPath : List (Fin 42) := [7, 8, 9, 10, 11, 12, 13, 14, 15]
def gapTrace (b p : Word) : List Observation :=
  [⟨b+36,3,some ((p),8),none⟩,
   ⟨b+39,7,none,some ((p),8)⟩,
   ⟨b+46,4,none,none⟩,
   ⟨b+50,2,none,none⟩,
   ⟨b+52,4,none,none⟩,
   ⟨b+56,4,none,none⟩,
   ⟨b+60,2,none,none⟩,
   ⟨b+62,4,none,none⟩,
   ⟨b+66,2,none,none⟩]

def recordPath : List (Fin 42) := [7, 8, 9, 10, 16, 17]
def recordTrace (b p : Word) : List Observation :=
  [⟨b+36,3,some ((p),8),none⟩,
   ⟨b+39,7,none,some ((p),8)⟩,
   ⟨b+46,4,none,none⟩,
   ⟨b+50,2,none,none⟩,
   ⟨b+68,8,none,some ((p+16),8)⟩,
   ⟨b+76,3,none,none⟩]

def checkPath : List (Fin 42) := [18, 19]
def checkTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+79,4,none,none⟩,
   ⟨b+83,2,none,none⟩]

def sendPath : List (Fin 42) := [20, 21, 22, 23, 24]
def sendTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+85,5,none,some ((frame s+40),8)⟩,
   ⟨b+90,5,none,some ((frame s+48),8)⟩,
   ⟨b+95,5,none,some ((frame s+56),8)⟩,
   ⟨b+100,3,none,none⟩,
   ⟨b+103,5,none,some ((link s),8)⟩]

def reloadPath : List (Fin 42) := [25, 26, 27]
def reloadTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+108,5,some ((frame s+40),8),none⟩,
   ⟨b+113,5,some ((frame s+48),8),none⟩,
   ⟨b+118,5,some ((frame s+56),8),none⟩]

def tickPath : List (Fin 42) := [28, 29]
def tickTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+123,4,none,none⟩,
   ⟨b+127,2,none,none⟩]

def switchPath : List (Fin 42) := [30, 31, 32, 33, 34, 35, 36, 37]
def switchTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+129,5,some ((frame s+32),8),none⟩,
   ⟨b+134,4,none,none⟩,
   ⟨b+138,2,none,none⟩,
   ⟨b+140,4,some ((context s+88),8),none⟩,
   ⟨b+144,3,none,none⟩,
   ⟨b+147,4,some ((context s+8),8),none⟩,
   ⟨b+151,4,some ((context s+24),8),none⟩,
   ⟨b+155,2,none,none⟩]

def donePath : List (Fin 42) := [30, 31, 32]
def doneTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+129,5,some ((frame s+32),8),none⟩,
   ⟨b+134,4,none,none⟩,
   ⟨b+138,2,none,none⟩]

def leavePath : List (Fin 42) := [39, 40, 41]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+162,2,none,none⟩,
   ⟨b+164,4,none,none⟩,
   ⟨b+168,1,some ((s.regs.rsp),8),none⟩]

def cleanupPath : List (Fin 42) := [38]
def cleanupTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+157,5,none,some ((link s),8)⟩]

structure CloseReady (r : Rights) (b : Word) (fd : Word) (u : Cpu) : Prop where
  sole : fd ≠ noneSocket
  pc : u.rip = api b
  live : u.ms = none
  descriptor : u.regs.rcx = fd
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 6
  resume : ret u = resume b
  returnRead : r.read u.regs.rsp 8
  extent : u.regs.rsp.toNat + 40 ≤ 2^64
  home : r.write (u.regs.rsp+8) 32

/-- A completed close consumes the exclusive non-lingering descriptor.
    No borrowed buffer is retained or accessed by this operation. -/
structure Reply (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  home : ∀ p, ¬Region (u.regs.rsp+8) 32 p → v.mem.read p = u.mem.read p

end Libp2p.ShellClose.X86_64.Windows
