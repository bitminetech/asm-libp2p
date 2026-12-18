import Models.ShellFlushARM64LinuxTrace
namespace Libp2p.ShellFlush.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def response : Reply → Word
  | .accepted n => word n
  | .blocked => -11
  | .failed e => -(word e)

def errorCode : Reply → Nat
  | .accepted _ => 0
  | .blocked => 11
  | .failed e => e

def rawResult (rc : Reply) : Word :=
  response rc


structure Native (b dest back : Word) (u : State) : Prop where
  pc : u.pc = dest
  live : u.status = .Running
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 4 = true
  resume : u.pc+4 = back
  trap : (program b).fetchMem u.mem u.pc = some (.system false 0)

structure SendReady (b : Word) (s : State) (l : ShellDrop.Lease)
    (x : Attempt) (u : State) : Prop where
  native : Native b (api b) (resume b) u
  sole : ShellDrop.Eligible l
  socket : u.readReg64 .x0 = l.socket
  address : u.readReg64 .x1 = payload s + word x.offset
  size : u.readReg64 (.gpr 2) = word x.length
  flags : u.readReg64 (.gpr 3) = 16448
  readable : u.mem.canRead (payload s + word x.offset) x.length = true
  bytes : ∀ j < x.length, u.mem.cells (payload s + word x.offset + word j) =
    s.mem.cells (payload s + word x.offset + word j)
  destination : u.readReg64 (.gpr 4) = 0 ∧ u.readReg64 (.gpr 5) = 0
  number : u.readReg64 (.gpr 8) = 206

structure Resume (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.pc+4
  stack : v.sp = u.sp
  keep : Kept u v
  link : v.readReg64 .lr = u.readReg64 .lr
  memory : v.mem = u.mem


def SendReply (rc : Reply) (u v : State) :=
  Resume u v ∧ v.readReg64 .x0 = rawResult rc

def AtCall (s : State) (p back n d err : Word) (u : State) :=
  u.pc = p ∧ u.status = .Running ∧ Held s u ∧ u.sp = frame s ∧
    u.pc+4 = back ∧ u.readReg64 (.gpr 19) = context s ∧
    u.readReg64 (.gpr 20) = events s ∧ u.readReg64 (.gpr 21) = n ∧
    u.readReg64 (.gpr 22) = d ∧ u.readReg64 (.gpr 23) = err

end Libp2p.ShellFlush.ARM64.Linux
