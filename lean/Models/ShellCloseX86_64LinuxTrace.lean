import Models.ShellCloseX86_64LinuxBoundary
namespace Libp2p.ShellClose.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def enterPath : List (Fin 40) := [0, 1, 2, 3, 4, 5, 6]
def enterTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,4,none,none⟩,
   ⟨b+4,5,none,some ((frame s+32),8)⟩,
   ⟨b+9,8,none,some ((context s+32),8)⟩,
   ⟨b+17,8,none,some ((context s+96),8)⟩,
   ⟨b+25,4,none,none⟩,
   ⟨b+29,5,none,none⟩,
   ⟨b+34,2,none,none⟩]

def flatPath : List (Fin 40) := [7, 8, 9, 10, 11, 12, 13]
def flatTrace (b p : Word) : List Observation :=
  [⟨b+36,3,some ((p),8),none⟩,
   ⟨b+39,7,none,some ((p),8)⟩,
   ⟨b+46,4,none,none⟩,
   ⟨b+50,2,none,none⟩,
   ⟨b+52,4,none,none⟩,
   ⟨b+56,4,none,none⟩,
   ⟨b+60,2,none,none⟩]

def gapPath : List (Fin 40) := [7, 8, 9, 10, 11, 12, 13, 14, 15]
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

def recordPath : List (Fin 40) := [7, 8, 9, 10, 16, 17]
def recordTrace (b p : Word) : List Observation :=
  [⟨b+36,3,some ((p),8),none⟩,
   ⟨b+39,7,none,some ((p),8)⟩,
   ⟨b+46,4,none,none⟩,
   ⟨b+50,2,none,none⟩,
   ⟨b+68,8,none,some ((p+16),8)⟩,
   ⟨b+76,3,none,none⟩]

def checkPath : List (Fin 40) := [18, 19]
def checkTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+79,4,none,none⟩,
   ⟨b+83,2,none,none⟩]

def sendPath : List (Fin 40) := [20, 21, 22, 23]
def sendTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+85,5,none,some ((frame s+40),8)⟩,
   ⟨b+90,5,none,some ((frame s+48),8)⟩,
   ⟨b+95,5,none,some ((frame s+56),8)⟩,
   ⟨b+100,5,none,none⟩]

def reloadPath : List (Fin 40) := [24, 25, 26]
def reloadTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+107,5,some ((frame s+40),8),none⟩,
   ⟨b+112,5,some ((frame s+48),8),none⟩,
   ⟨b+117,5,some ((frame s+56),8),none⟩]

def tickPath : List (Fin 40) := [27, 28]
def tickTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+122,4,none,none⟩,
   ⟨b+126,2,none,none⟩]

def switchPath : List (Fin 40) := [29, 30, 31, 32, 33, 34, 35, 36]
def switchTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+128,5,some ((frame s+32),8),none⟩,
   ⟨b+133,4,none,none⟩,
   ⟨b+137,2,none,none⟩,
   ⟨b+139,4,some ((context s+88),8),none⟩,
   ⟨b+143,3,none,none⟩,
   ⟨b+146,4,some ((context s+8),8),none⟩,
   ⟨b+150,4,some ((context s+24),8),none⟩,
   ⟨b+154,2,none,none⟩]

def donePath : List (Fin 40) := [29, 30, 31]
def doneTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+128,5,some ((frame s+32),8),none⟩,
   ⟨b+133,4,none,none⟩,
   ⟨b+137,2,none,none⟩]

def leavePath : List (Fin 40) := [37, 38, 39]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+156,2,none,none⟩,
   ⟨b+158,4,none,none⟩,
   ⟨b+162,1,some ((s.regs.rsp),8),none⟩]

structure CloseReady (r : Rights) (b : Word) (fd : Word) (u : Cpu) : Prop where
  sole : fd ≠ noneSocket
  pc : u.rip = api b
  live : u.ms = none
  descriptor : u.regs.rdi = fd
  stack : u.regs.rsp.toNat % 16 = 0
  executable : r.execute u.rip 2
  number : u.regs.rax = 3
  trap : ImageLoaded b u.mem ∧ image[105]? = some 0x0f ∧ image[106]? = some 0x05

/-- A completed close consumes the exclusive non-lingering descriptor.
    No borrowed buffer is retained or accessed by this operation. -/
structure Reply (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = u.rip+2
  stack : v.regs.rsp = u.regs.rsp
  keep : Kept u v
  memory : v.mem = u.mem

end Libp2p.ShellClose.X86_64.Linux
