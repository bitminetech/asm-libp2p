import Models.PeerScoreARM64Calls
namespace Libp2p.PeerScore.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

variable {c : Call} {s t u : State} {m n : Arm64.Memory} {x y v : Word}
set_option maxRecDepth 100000
set_option maxHeartbeats 55000000
set_option linter.unusedSimpArgs false


structure Restored (c : Call) (s u : State) : Prop where
  status : u.readReg64 .x0 = 0
  live : u.status = .Running
  pc : u.pc = c.caller
  stack : u.sp = c.stack
  link : u.readReg64 .lr = c.caller
  preserved : kept s u
  x19 : u.readReg64 .x19 = s.readReg64 .x19
  x20 : u.readReg64 .x20 = s.readReg64 .x20
  x21 : u.readReg64 .x21 = s.readReg64 .x21
  x22 : u.readReg64 .x22 = s.readReg64 .x22
  x23 : u.readReg64 .x23 = s.readReg64 .x23
  x24 : u.readReg64 .x24 = s.readReg64 .x24
  x25 : u.readReg64 .x25 = s.readReg64 .x25
  x26 : u.readReg64 .x26 = s.readReg64 .x26
  x27 : u.readReg64 .x27 = s.readReg64 .x27
  x28 : u.readReg64 .x28 = s.readReg64 .x28
  x29 : u.readReg64 .x29 = s.readReg64 .x29

end Libp2p.PeerScore.ARM64
