import Models.ShellDropX86_64WindowsBoundary
namespace Libp2p.ShellDrop.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)
open ShellConnEvent

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def checkPath : List (Fin 31) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def checkTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,4,none,none⟩,
   ⟨b+4,3,some ((events s),8),none⟩,
   ⟨b+7,4,some ((events s+8),8),none⟩,
   ⟨b+11,4,some ((events s+16),8),none⟩,
   ⟨b+15,5,none,none⟩,
   ⟨b+20,3,none,none⟩,
   ⟨b+23,3,none,none⟩,
   ⟨b+26,3,none,none⟩,
   ⟨b+29,2,none,none⟩]

def takePath : List (Fin 31) := [9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]
def takeTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+31,4,some ((entry s+8),8),none⟩,
   ⟨b+35,3,some ((errorPtr s),8),none⟩,
   ⟨b+38,3,some ((entry s),8),none⟩,
   ⟨b+41,3,none,none⟩,
   ⟨b+44,3,none,none⟩,
   ⟨b+47,4,none,some ((events s+16),8)⟩,
   ⟨b+51,3,none,some ((dest (events s) q),8)⟩,
   ⟨b+54,5,none,none⟩,
   ⟨b+59,4,none,some ((dest (events s) q+8),8)⟩,
   ⟨b+63,4,none,some ((dest (events s) q+16),8)⟩,
   ⟨b+67,4,none,some ((dest (events s) q+24),8)⟩,
   ⟨b+71,7,none,some ((entry s),8)⟩,
   ⟨b+78,2,none,none⟩,
   ⟨b+80,4,none,some ((entry s+16),8)⟩,
   ⟨b+84,4,none,some ((entry s+24),8)⟩,
   ⟨b+88,3,none,none⟩,
   ⟨b+91,5,none,some ((link s),8)⟩]

def denyPath : List (Fin 31) := [28, 29, 30]
def denyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+100,5,none,none⟩,
   ⟨b+105,4,none,none⟩,
   ⟨b+109,1,some (s.regs.rsp,8),none⟩]

def donePath : List (Fin 31) := [26, 27, 29, 30]
def doneTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+96,2,none,none⟩,
   ⟨b+98,2,none,none⟩,
   ⟨b+105,4,none,none⟩,
   ⟨b+109,1,some (s.regs.rsp,8),none⟩]

def result (s : Cpu) (q : Request) := commit (fun m : Mem => m.writeSize .q) (entry s) (events s) q (s.mem)

def FinalMemory (s : Cpu) (q : Request) (m : Mem) :=
  ∀ p, ¬body s p → m.read p = (result s q).read p

structure CloseReady (r : Rights) (b : Word) (l : Lease) (u : Cpu) : Prop where
  sole : Eligible l
  pc : u.rip = api b
  live : u.ms = none
  descriptor : u.regs.rcx = l.socket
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

end Libp2p.ShellDrop.X86_64.Windows
