import Models.ShellDropX86_64LinuxBoundary
namespace Libp2p.ShellDrop.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open ShellConnEvent

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def checkPath : List (Fin 29) := [0, 1, 2, 3, 4, 5, 6, 7]
def checkTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,3,some ((events s),8),none⟩,
   ⟨b+3,4,some ((events s+8),8),none⟩,
   ⟨b+7,4,some ((events s+16),8),none⟩,
   ⟨b+11,5,none,none⟩,
   ⟨b+16,3,none,none⟩,
   ⟨b+19,3,none,none⟩,
   ⟨b+22,3,none,none⟩,
   ⟨b+25,2,none,none⟩]

def takePath : List (Fin 29) := [8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
def takeTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+27,4,some ((entry s+8),8),none⟩,
   ⟨b+31,3,some ((errorPtr s),8),none⟩,
   ⟨b+34,3,some ((entry s),8),none⟩,
   ⟨b+37,3,none,none⟩,
   ⟨b+40,3,none,none⟩,
   ⟨b+43,4,none,some ((events s+16),8)⟩,
   ⟨b+47,3,none,some ((dest (events s) q),8)⟩,
   ⟨b+50,5,none,none⟩,
   ⟨b+55,4,none,some ((dest (events s) q+8),8)⟩,
   ⟨b+59,4,none,some ((dest (events s) q+16),8)⟩,
   ⟨b+63,4,none,some ((dest (events s) q+24),8)⟩,
   ⟨b+67,7,none,some ((entry s),8)⟩,
   ⟨b+74,2,none,none⟩,
   ⟨b+76,4,none,some ((entry s+16),8)⟩,
   ⟨b+80,4,none,some ((entry s+24),8)⟩,
   ⟨b+84,3,none,none⟩,
   ⟨b+87,5,none,none⟩]

def denyPath : List (Fin 29) := [27, 28]
def denyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+97,5,none,none⟩,
   ⟨b+102,1,some (s.regs.rsp,8),none⟩]

def donePath : List (Fin 29) := [25, 26]
def doneTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+94,2,none,none⟩,
   ⟨b+96,1,some (s.regs.rsp,8),none⟩]

def result (s : Cpu) (q : Request) := commit (fun m : Mem => m.writeSize .q) (entry s) (events s) q (s.mem)

def FinalMemory (s : Cpu) (q : Request) (m : Mem) :=
  ∀ p, ¬body s p → m.read p = (result s q).read p

structure CloseReady (r : Rights) (b : Word) (l : Lease) (u : Cpu) : Prop where
  sole : Eligible l
  pc : u.rip = api b
  live : u.ms = none
  descriptor : u.regs.rdi = l.socket
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 2
  number : u.regs.rax = 3
  trap : ImageLoaded b u.mem ∧ image[92]? = some 0x0f ∧ image[93]? = some 0x05

/-- A completed close consumes the exclusive non-lingering descriptor.
    No borrowed buffer is retained or accessed by this operation. -/
structure Reply (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = u.rip+2
  stack : v.regs.rsp = u.regs.rsp
  keep : Kept u v
  memory : v.mem = u.mem

end Libp2p.ShellDrop.X86_64.Linux
