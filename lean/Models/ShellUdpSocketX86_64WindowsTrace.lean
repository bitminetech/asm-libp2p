import Models.ShellUdpSocketX86_64WindowsBoundary
namespace Libp2p.ShellUdpSocket.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def launchTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,⟨b+4,5,none,some (slot s,8)⟩,⟨b+9,3,some (context s,8),none⟩,
   ⟨b+12,5,none,none⟩,⟨b+17,6,none,none⟩,⟨b+23,5,none,some (outerLink s,8)⟩]

def rejectTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+28,5,some (slot s,8),none⟩,⟨b+33,3,none,some (context s,8)⟩,⟨b+36,4,none,none⟩,
   ⟨b+40,2,none,none⟩,⟨b+64,5,none,some (outerLink s,8)⟩]

def admitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+28,5,some (slot s,8),none⟩,⟨b+33,3,none,some (context s,8)⟩,⟨b+36,4,none,none⟩,
   ⟨b+40,2,none,none⟩,⟨b+42,5,none,some (outerLink s,8)⟩]

def denyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+47,3,none,none⟩,⟨b+50,2,none,none⟩,⟨b+64,5,none,some (outerLink s,8)⟩]

def acceptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+47,3,none,none⟩,⟨b+50,2,none,none⟩,⟨b+52,5,some (slot s,8),none⟩,
   ⟨b+57,5,none,some (outerLink s,8)⟩]

def abandonTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+69,2,none,none⟩,⟨b+71,3,none,none⟩,⟨b+74,5,some (slot s,8),none⟩,
   ⟨b+79,3,some (context s,8),none⟩,⟨b+82,3,none,some (context s,8)⟩,⟨b+85,4,none,none⟩,
   ⟨b+89,2,none,none⟩]

def releaseTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+69,2,none,none⟩,⟨b+71,3,none,none⟩,⟨b+74,5,some (slot s,8),none⟩,
   ⟨b+79,3,some (context s,8),none⟩,⟨b+82,3,none,some (context s,8)⟩,⟨b+85,4,none,none⟩,
   ⟨b+89,2,none,none⟩,⟨b+91,5,none,some (outerLink s,8)⟩]

def exitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+96,2,none,none⟩,⟨b+98,4,none,none⟩,⟨b+102,1,some (s.regs.rsp,8),none⟩]

def ignoreTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+62,2,none,none⟩]

def exitPC (b : Word) := b+96

structure Native (r : Rights) (dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  resume : ret u = back
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 6
  returnRead : r.read u.regs.rsp 8
  extent : u.regs.rsp.toNat + 40 ≤ 2^64
  home : r.write (u.regs.rsp+8) 32

def SocketReady (r : Rights) (b : Word) (u : Cpu) (op : Request) :=
  Native r (openPC b) (openRet b) u ∧
    u.regs.rcx = op.family ∧ u.regs.rdx = op.kind ∧ u.regs.r8 = op.protocol

def CloseReady (r : Rights) (b : Word) (u : Cpu) (fd : Word) :=
  Native r (closePC b) (closeRet b) u ∧ u.regs.rcx = fd ∧ fd ≠ invalid

structure Reply (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ x, ¬Region (u.regs.rsp+8) 32 x → v.mem.read x = u.mem.read x

def returned (v : Cpu) : Word := v.regs.rax

def ErrorReply (u v : Cpu) (err : Code) :=
  Reply u v ∧ (v.regs.rax).setWidth 32 = err

end Libp2p.ShellUdpSocket.X86_64.Windows
