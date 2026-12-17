import Models.ShellUdpSocketX86_64MacOSBoundary
namespace Libp2p.ShellUdpSocket.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def launchTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,⟨b+4,4,none,some (slot s,8)⟩,⟨b+8,3,some (context s,8),none⟩,
   ⟨b+11,5,none,none⟩,⟨b+16,2,none,none⟩,⟨b+18,5,none,some (outerLink s,8)⟩]

def rejectTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+23,3,none,none⟩,⟨b+26,4,some (slot s,8),none⟩,⟨b+30,3,none,some (context s,8)⟩,
   ⟨b+33,4,none,none⟩,⟨b+37,2,none,none⟩,⟨b+61,5,none,some (outerLink s,8)⟩]

def admitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+23,3,none,none⟩,⟨b+26,4,some (slot s,8),none⟩,⟨b+30,3,none,some (context s,8)⟩,
   ⟨b+33,4,none,none⟩,⟨b+37,2,none,none⟩,⟨b+39,4,none,none⟩,
   ⟨b+43,5,none,some (outerLink s,8)⟩]

def denyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+48,4,some (slot s,8),none⟩,⟨b+52,4,some (context s+40,8),none⟩,⟨b+56,3,none,none⟩,
   ⟨b+59,2,none,none⟩,⟨b+61,5,none,some (outerLink s,8)⟩]

def acceptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+48,4,some (slot s,8),none⟩,⟨b+52,4,some (context s+40,8),none⟩,⟨b+56,3,none,none⟩,
   ⟨b+59,2,none,none⟩]

def abandonTrace (τ : Word) (b : Word) (s : Cpu) : List Observation :=
  [⟨b+66,2,some (τ,4),none⟩,⟨b+68,3,none,none⟩,⟨b+71,4,some (slot s,8),none⟩,
   ⟨b+75,3,some (context s,8),none⟩,⟨b+78,3,none,some (context s,8)⟩,⟨b+81,4,none,none⟩,
   ⟨b+85,2,none,none⟩]

def releaseTrace (τ : Word) (b : Word) (s : Cpu) : List Observation :=
  [⟨b+66,2,some (τ,4),none⟩,⟨b+68,3,none,none⟩,⟨b+71,4,some (slot s,8),none⟩,
   ⟨b+75,3,some (context s,8),none⟩,⟨b+78,3,none,some (context s,8)⟩,⟨b+81,4,none,none⟩,
   ⟨b+85,2,none,none⟩,⟨b+87,5,none,some (outerLink s,8)⟩]

def exitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+92,2,none,none⟩,⟨b+94,4,none,none⟩,⟨b+98,1,some (s.regs.rsp,8),none⟩]

def exitPC (b : Word) := b+92

structure Native (r : Rights) (dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  resume : ret u = back
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 5
  returnRead : r.read u.regs.rsp 8
  extent : u.regs.rsp.toNat + 8 ≤ 2^64

def SocketReady (r : Rights) (b : Word) (u : Cpu) (op : Request) :=
  Native r (openPC b) (openRet b) u ∧
    u.regs.rdi = op.family ∧ u.regs.rsi = op.kind ∧ u.regs.rdx = op.protocol

def CloseReady (r : Rights) (b : Word) (u : Cpu) (fd : Word) :=
  Native r (closePC b) (closeRet b) u ∧ u.regs.rdi = fd ∧ fd ≠ invalid

structure Reply (τ : Word) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ x, ¬Region τ 4 x → v.mem.read x = u.mem.read x

def returned (v : Cpu) : Word := (v.regs.rax).setWidth 32 |>.signExtend 64

def ErrorReply (τ : Word) (u v : Cpu) (err : Code) :=
  Reply τ u v ∧ v.regs.rax = τ ∧ v.mem.readSize .d τ = err.setWidth 64

end Libp2p.ShellUdpSocket.X86_64.MacOS
