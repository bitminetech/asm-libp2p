import Models.CtlPruneARM64Parse

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

structure ScanRun (c : Call) (pos : Nat) (t u : State) (xs : List PbNext.Label) : Prop where
  entry : PbNext.ARM64.CallBoundary c.decoder t (next c.a.q pos)
  schedule : PbNext.Schedule (next c.a.q pos) xs
  ran : PbNext.ARM64.Run c.decoder t u (next c.a.q pos)
  steps : PbNext.ARM64.Segment c.decoder t (PbNext.ARM64.events c.decoder t (next c.a.q pos) xs) u
  src : PbNext.ARM64.ptr t = c.a.chunk pos
  io : PbNext.ARM64.arg t = c.io

end Libp2p.CtlPrune.ARM64
