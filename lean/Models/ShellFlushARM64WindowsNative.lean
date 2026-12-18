import Models.ShellFlushARM64WindowsTrace
namespace Libp2p.ShellFlush.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def response : Reply → Word
  | .accepted n => word n
  | .blocked => -10035
  | .failed e => -(word e)

def errorCode : Reply → Nat
  | .accepted _ => 0
  | .blocked => 10035
  | .failed e => e

def rawResult (rc : Reply) : Word :=
  match rc with | .accepted n => word n | _ => -1


def signed32 (y : Word) : Word :=
  let lo := y &&& 0xffffffff#64
  if y.getLsbD 31 then lo ||| 0xffffffff00000000#64 else lo

structure Native (_b dest back : Word) (u : State) : Prop where
  pc : u.pc = dest
  live : u.status = .Running
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 12 = true
  resume : u.readReg64 .lr = back

structure SendReady (b : Word) (s : State) (l : ShellDrop.Lease)
    (x : Attempt) (u : State) : Prop where
  native : Native b (api b) (resume b) u
  sole : ShellDrop.Eligible l
  socket : u.readReg64 .x0 = l.socket
  address : u.readReg64 .x1 = payload s + word x.offset
  size : u.readReg64 (.gpr 2) = word x.length
  flags : u.readReg64 (.gpr 3) = 0
  readable : u.mem.canRead (payload s + word x.offset) x.length = true
  bytes : ∀ j < x.length, u.mem.cells (payload s + word x.offset + word j) =
    s.mem.cells (payload s + word x.offset + word j)

structure Resume (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v
  memory : v.mem = u.mem


def SendReply (rc : Reply) (u v : State) :=
  Resume u v ∧ signed32 (v.readReg64 .x0) = rawResult rc

def ErrorReply (err : Nat) (u v : State) :=
  Resume u v ∧ ((v.readReg64 .x0).setWidth 32).setWidth 64 = word err

def AtCall (s : State) (p back n d err : Word) (u : State) :=
  u.pc = p ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
    u.readReg64 .lr = back ∧ u.readReg64 (.gpr 19) = context s ∧
    u.readReg64 (.gpr 20) = events s ∧ u.readReg64 (.gpr 21) = n ∧
    u.readReg64 (.gpr 22) = d ∧ u.readReg64 (.gpr 23) = err

end Libp2p.ShellFlush.ARM64.Windows
