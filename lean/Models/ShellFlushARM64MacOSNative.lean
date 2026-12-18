import Models.ShellFlushARM64MacOSTrace
namespace Libp2p.ShellFlush.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def response : Reply → Word
  | .accepted n => word n
  | .blocked => -35
  | .failed e => -(word e)

def errorCode : Reply → Nat
  | .accepted _ => 0
  | .blocked => 35
  | .failed e => e

def rawResult (rc : Reply) : Word :=
  match rc with | .accepted n => word n | _ => -1


structure Native (_b dest back : Word) (u : State) : Prop where
  pc : u.pc = dest
  live : u.status = .Running
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 4 = true
  resume : u.readReg64 .lr = back

structure SendReady (b : Word) (s : State) (l : ShellDrop.Lease)
    (x : Attempt) (u : State) : Prop where
  native : Native b (api b) (resume b) u
  sole : ShellDrop.Eligible l
  socket : u.readReg64 .x0 = l.socket
  address : u.readReg64 .x1 = payload s + word x.offset
  size : u.readReg64 (.gpr 2) = word x.length
  flags : u.readReg64 (.gpr 3) = 128
  readable : u.mem.canRead (payload s + word x.offset) x.length = true
  bytes : ∀ j < x.length, u.mem.cells (payload s + word x.offset + word j) =
    s.mem.cells (payload s + word x.offset + word j)

structure Resume (τ : Word) (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  perms : ∀ x, v.mem.perm x = u.mem.perm x
  readable : ∀ x n, u.mem.canRead x n = true → v.mem.canRead x n = true
  writable : ∀ x n, v.mem.canWrite x n = u.mem.canWrite x n
  changes : ∀ x, ¬Contains τ 4 x → v.mem.cells x = u.mem.cells x


def SendReply (τ : Word) (rc : Reply) (u v : State) :=
  Resume τ u v ∧ v.readReg64 .x0 = rawResult rc

def ErrorReply (τ : Word) (err : Nat) (u v : State) :=
  Resume τ u v ∧ v.readReg64 .x0 = τ ∧ ((v.mem.read32 τ).setWidth 64) = word err

def AtCall (s : State) (p back n d err : Word) (u : State) :=
  u.pc = p ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
    u.readReg64 .lr = back ∧ u.readReg64 (.gpr 19) = context s ∧
    u.readReg64 (.gpr 20) = events s ∧ u.readReg64 (.gpr 21) = n ∧
    u.readReg64 (.gpr 22) = d ∧ u.readReg64 (.gpr 23) = err

end Libp2p.ShellFlush.ARM64.MacOS
