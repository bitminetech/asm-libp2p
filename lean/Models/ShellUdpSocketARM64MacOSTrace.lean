import Models.ShellUdpSocketARM64MacOSBoundary
namespace Libp2p.ShellUdpSocket.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

def launchTrace (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),(b+4,[]),(b+8,[.write (slot s) 8]),
   (b+12,[.read (context s) 8]),(b+16,[]),(b+20,[]),
   (b+24,[])]

def rejectTrace (b : Word) (s : State) : List Observation :=
  [(b+28,[]),(b+32,[.read (slot s) 8]),(b+36,[.write (context s) 8]),
   (b+40,[]),(b+44,[]),(b+72,[])]

def admitTrace (b : Word) (s : State) : List Observation :=
  [(b+28,[]),(b+32,[.read (slot s) 8]),(b+36,[.write (context s) 8]),
   (b+40,[]),(b+44,[]),(b+48,[]),
   (b+52,[]),(b+56,[])]

def denyTrace (b : Word) (s : State) : List Observation :=
  [(b+60,[.read (slot s) 8]),(b+64,[.read (context s+40) 8]),(b+68,[]),
   (b+72,[])]

def acceptTrace (b : Word) (s : State) : List Observation :=
  [(b+60,[.read (slot s) 8]),(b+64,[.read (context s+40) 8]),(b+68,[])]

def abandonTrace (τ : Word) (b : Word) (s : State) : List Observation :=
  [(b+76,[.read (τ) 4]),(b+80,[.read (slot s) 8]),(b+84,[.read (context s) 8]),
   (b+88,[]),(b+92,[.write (context s) 8]),(b+96,[]),
   (b+100,[])]

def releaseTrace (τ : Word) (b : Word) (s : State) : List Observation :=
  [(b+76,[.read (τ) 4]),(b+80,[.read (slot s) 8]),(b+84,[.read (context s) 8]),
   (b+88,[]),(b+92,[.write (context s) 8]),(b+96,[]),
   (b+100,[]),(b+104,[])]

def exitTrace (b : Word) (s : State) : List Observation :=
  [(b+108,[]),(b+112,[.read (frame s) 8,.read (frame s+8) 8]),(b+116,[])]

def exitPC (b : Word) := b+108

structure Native (dest back : Word) (u : State) : Prop where
  pc : u.pc = dest
  live : u.status = .Running
  resume : u.readReg64 .lr = back
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 4 = true

def SocketReady (b : Word) (u : State) (op : Request) :=
  Native (openPC b) (openRet b) u ∧
    u.readReg64 .x0 = op.family ∧ u.readReg64 .x1 = op.kind ∧ u.readReg64 (.gpr 2) = op.protocol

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

end Libp2p.ShellUdpSocket.ARM64.MacOS
