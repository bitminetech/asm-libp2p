import Models.ShellAcceptPendingARM64WindowsService
import Models.ShellAcceptPendingARM64WindowsConverted
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


structure OptionReady (b : Word) (s : State) (fd : Word) (u : State) : Prop where
  native : Native b (api b) (resume b) u
  enabled : u.mem.read64 (frame s+200) = 1
  readable : u.mem.canRead (frame s+200) 8 = true
  socket : u.readReg64 .x0 = fd
  level : u.readReg64 .x1 = 6
  name : u.readReg64 (.gpr 2) = 1
  value : u.readReg64 (.gpr 3) = frame s+200
  size : u.readReg64 (.gpr 4) = 4

structure OptionReply (_q : Request) (u v : State) : Prop where
  live : v.status = .Running
  resume : v.pc = u.readReg64 .lr
  stack : v.sp = u.sp
  keep : Kept u v

  perms : ∀ x, v.mem.perm x = u.mem.perm x
  readable : ∀ x n, u.mem.canRead x n = true → v.mem.canRead x n = true
  writable : ∀ x n, v.mem.canWrite x n = u.mem.canWrite x n
  changes : ∀ x, v.mem.cells x = u.mem.cells x

end Libp2p.ShellAcceptPending.ARM64.Windows
