import Models.ShellAcceptOneX86_64MacOSBoundary
namespace Libp2p.ShellAcceptOne.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def launchTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,⟨b+4,4,none,some (slot s,8)⟩,⟨b+8,3,some (context s,8),none⟩,
   ⟨b+11,5,none,some (outerLink s,8)⟩]

def rejectTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+16,3,none,none⟩,⟨b+19,4,some (slot s,8),none⟩,⟨b+23,3,none,some (context s,8)⟩,
   ⟨b+26,4,none,none⟩,⟨b+30,2,none,none⟩,⟨b+54,5,none,some (outerLink s,8)⟩]

def admitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+16,3,none,none⟩,⟨b+19,4,some (slot s,8),none⟩,⟨b+23,3,none,some (context s,8)⟩,
   ⟨b+26,4,none,none⟩,⟨b+30,2,none,none⟩,⟨b+32,4,none,none⟩,
   ⟨b+36,5,none,some (outerLink s,8)⟩]

def denyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+41,4,some (slot s,8),none⟩,⟨b+45,4,some (context s+40,8),none⟩,⟨b+49,3,none,none⟩,
   ⟨b+52,2,none,none⟩,⟨b+54,5,none,some (outerLink s,8)⟩]

def acceptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+41,4,some (slot s,8),none⟩,⟨b+45,4,some (context s+40,8),none⟩,⟨b+49,3,none,none⟩,
   ⟨b+52,2,none,none⟩]

def abandonTrace (τ : Word) (b : Word) (s : Cpu) : List Observation :=
  [⟨b+59,2,some (τ,4),none⟩,⟨b+61,3,none,none⟩,⟨b+64,4,some (slot s,8),none⟩,
   ⟨b+68,3,some (context s,8),none⟩,⟨b+71,3,none,some (context s,8)⟩,⟨b+74,4,none,none⟩,
   ⟨b+78,2,none,none⟩]

def releaseTrace (τ : Word) (b : Word) (s : Cpu) : List Observation :=
  [⟨b+59,2,some (τ,4),none⟩,⟨b+61,3,none,none⟩,⟨b+64,4,some (slot s,8),none⟩,
   ⟨b+68,3,some (context s,8),none⟩,⟨b+71,3,none,some (context s,8)⟩,⟨b+74,4,none,none⟩,
   ⟨b+78,2,none,none⟩,⟨b+80,5,none,some (outerLink s,8)⟩]

def exitTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+85,2,none,none⟩,⟨b+87,4,none,none⟩,⟨b+91,1,some (s.regs.rsp,8),none⟩]

def exitPC (b : Word) := b+85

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
    u.regs.rdi = op.listener ∧ u.regs.rsi = op.address ∧ u.regs.rdx = op.length ∧
    u.mem.readSize .q op.length = 128 ∧
    r.write op.address 128 ∧ r.read op.length 4 ∧ r.write op.length 4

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

structure AcceptReply (τ : Word) (s : Cpu) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ x, ¬peerArea s x → ¬Region τ 4 x → v.mem.read x = u.mem.read x
  upperLength : ((v.mem.readSize .q (lengthPtr s)).setWidth 32).setWidth 64 = v.mem.readSize .q (lengthPtr s)
  accepted : returned v ≠ invalid → returned v ≠ listener s ∧ v.mem.readSize .q (lengthPtr s) ≤ 128

end Libp2p.ShellAcceptOne.X86_64.MacOS
