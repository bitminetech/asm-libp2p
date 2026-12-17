import Models.ShellAcceptOneARM64MacOSBoundary
namespace Libp2p.ShellAcceptOne.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def launchTrace (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),(b+8,[.write (slot s) 8]),
   (b+12,[.read (context s) 8]),(b+16,[])]

def rejectTrace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),(b+24,[.read (slot s) 8]),(b+28,[.write (context s) 8]),
   (b+32,[]),(b+36,[]),(b+64,[])]

def admitTrace (b : Word) (s : State) : List Observation :=
  [(b+20,[]),(b+24,[.read (slot s) 8]),(b+28,[.write (context s) 8]),
   (b+32,[]),(b+36,[]),(b+40,[]),
   (b+44,[]),(b+48,[])]

def denyTrace (b : Word) (s : State) : List Observation :=
  [(b+52,[.read (slot s) 8]),(b+56,[.read (context s+40) 8]),(b+60,[]),
   (b+64,[])]

def acceptTrace (b : Word) (s : State) : List Observation :=
  [(b+52,[.read (slot s) 8]),(b+56,[.read (context s+40) 8]),(b+60,[])]

def abandonTrace (τ : Word) (b : Word) (s : State) : List Observation :=
  [(b+68,[.read (τ) 4]),(b+72,[.read (slot s) 8]),(b+76,[.read (context s) 8]),
   (b+80,[]),(b+84,[.write (context s) 8]),(b+88,[]),
   (b+92,[])]

def releaseTrace (τ : Word) (b : Word) (s : State) : List Observation :=
  [(b+68,[.read (τ) 4]),(b+72,[.read (slot s) 8]),(b+76,[.read (context s) 8]),
   (b+80,[]),(b+84,[.write (context s) 8]),(b+88,[]),
   (b+92,[]),(b+96,[])]

def exitTrace (b : Word) (s : State) : List Observation :=
  [(b+100,[]),(b+104,[.read (frame s) 8,.read (frame s+8) 8]),(b+108,[])]

def exitPC (b : Word) := b+100

structure Native (dest back : Word) (u : State) : Prop where
  pc : u.pc = dest
  live : u.status = .Running
  resume : u.readReg64 .lr = back
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 4 = true

def SocketReady (b : Word) (u : State) (op : Request) :=
  Native (openPC b) (openRet b) u ∧
    u.readReg64 .x0 = op.listener ∧ u.readReg64 .x1 = op.address ∧ u.readReg64 (.gpr 2) = op.length ∧
    u.mem.read64 op.length = 128 ∧
    u.mem.canWrite op.address 128 = true ∧ u.mem.canRead op.length 4 = true ∧ u.mem.canWrite op.length 4 = true

def CloseReady (b : Word) (u : State) (fd : Word) :=
  Native (closePC b) (closeRet b) u ∧ u.readReg64 .x0 = fd ∧ fd ≠ invalid

structure Reply (τ : Word) (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  perms : ∀ x, v.mem.perm x = u.mem.perm x
  readable : ∀ x n, u.mem.canRead x n = true → v.mem.canRead x n = true
  writable : ∀ x n, v.mem.canWrite x n = u.mem.canWrite x n
  changes : ∀ x, ¬Contains τ 4 x → v.mem.cells x = u.mem.cells x

def returned (v : State) : Word := (v.readReg64 .x0).setWidth 32 |>.signExtend 64

def ErrorReply (τ : Word) (u v : State) (err : Code) :=
  Reply τ u v ∧ v.readReg64 .x0 = τ ∧ v.mem.read32 τ = err

structure AcceptReply (τ : Word) (s : State) (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  perms : ∀ x, v.mem.perm x = u.mem.perm x
  readable : ∀ x n, u.mem.canRead x n = true → v.mem.canRead x n = true
  writable : ∀ x n, v.mem.canWrite x n = u.mem.canWrite x n
  changes : ∀ x, ¬peerArea s x → ¬Contains τ 4 x → v.mem.cells x = u.mem.cells x
  upperLength : ((v.mem.read64 (lengthPtr s)).setWidth 32).setWidth 64 = v.mem.read64 (lengthPtr s)
  accepted : returned v ≠ invalid → returned v ≠ listener s ∧ v.mem.read64 (lengthPtr s) ≤ 128

end Libp2p.ShellAcceptOne.ARM64.MacOS
