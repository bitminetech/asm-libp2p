import Models.ShellAcceptOneX86_64WindowsBoundary
namespace Libp2p.ShellAcceptOne.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def launchTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,⟨b+4,5,none,some (slot s,8)⟩,⟨b+9,3,some (context s,8),none⟩,
   ⟨b+12,3,none,none⟩,⟨b+15,3,none,none⟩,⟨b+18,5,none,some (outerLink s,8)⟩]

def rejectTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+23,5,some (slot s,8),none⟩,⟨b+28,3,none,some (context s,8)⟩,⟨b+31,4,none,none⟩,
   ⟨b+35,2,none,none⟩,⟨b+47,5,none,some (outerLink s,8)⟩]

def admitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+23,5,some (slot s,8),none⟩,⟨b+28,3,none,some (context s,8)⟩,⟨b+31,4,none,none⟩,
   ⟨b+35,2,none,none⟩,⟨b+37,5,none,some (outerLink s,8)⟩]

def denyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+42,3,none,none⟩,⟨b+45,2,none,none⟩,⟨b+47,5,none,some (outerLink s,8)⟩]

def acceptTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+42,3,none,none⟩,⟨b+45,2,none,none⟩]

def abandonTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+52,2,none,none⟩,⟨b+54,3,none,none⟩,⟨b+57,5,some (slot s,8),none⟩,
   ⟨b+62,3,some (context s,8),none⟩,⟨b+65,3,none,some (context s,8)⟩,⟨b+68,4,none,none⟩,
   ⟨b+72,2,none,none⟩]

def releaseTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+52,2,none,none⟩,⟨b+54,3,none,none⟩,⟨b+57,5,some (slot s,8),none⟩,
   ⟨b+62,3,some (context s,8),none⟩,⟨b+65,3,none,some (context s,8)⟩,⟨b+68,4,none,none⟩,
   ⟨b+72,2,none,none⟩,⟨b+74,5,none,some (outerLink s,8)⟩]

def exitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+79,2,none,none⟩,⟨b+81,4,none,none⟩,⟨b+85,1,some (s.regs.rsp,8),none⟩]

def exitPC (b : Word) := b+79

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
    u.regs.rcx = op.listener ∧ u.regs.rdx = op.address ∧ u.regs.r8 = op.length ∧
    u.mem.readSize .q op.length = 128 ∧
    r.write op.address 128 ∧ r.read op.length 4 ∧ r.write op.length 4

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

structure AcceptReply (s : Cpu) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ x, ¬peerArea s x → ¬Region (u.regs.rsp+8) 32 x → v.mem.read x = u.mem.read x
  upperLength : ((v.mem.readSize .q (lengthPtr s)).setWidth 32).setWidth 64 = v.mem.readSize .q (lengthPtr s)
  accepted : returned v ≠ invalid → returned v ≠ listener s ∧ v.mem.readSize .q (lengthPtr s) ≤ 128

end Libp2p.ShellAcceptOne.X86_64.Windows
