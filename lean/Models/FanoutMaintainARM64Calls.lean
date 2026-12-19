import Models.FanoutMaintainARM64Trace

namespace Libp2p.FanoutMaintain.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure ScanRun (c : Call) (k : Word) (q : Candidates.Request) (t u : State) : Prop where
  entry : Candidates.ARM64.CallBoundary c.candidates t q
  link : t.readReg64 .lr = k
  ran : Candidates.ARM64.Run c.candidates t u q
  events : Candidates.ARM64.Segment c.candidates t (Candidates.ARM64.events c.candidates t q) u

end Libp2p.FanoutMaintain.ARM64
