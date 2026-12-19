import Models.CtlPruneARM64Walk

namespace Libp2p.CtlPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)

abbrev LeaveTrace := List Observation

structure LeaveRun (c : Call) (i : Nat) (t u : State) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.ARM64.CallBoundary c.remove t (c.a.q.row i).mesh
  ran : MeshRemove.ARM64.Execution c.remove t u (c.a.q.row i).mesh
  events : xs = MeshRemove.ARM64.events c.remove t (c.a.q.row i).mesh
  stack : t.sp = c.frame
  link : t.readReg64 .lr = c.base+372
  cell : t.readReg64 .x0 = c.a.cell i
  topic : t.readReg64 .x1 = c.a.topic i
  clock : t.readReg64 .x2 = c.a.request+32
  scoring : t.readReg64 .x3 = c.a.request+40

def leaveCost (_c : Call) (_i : Nat) (xs : LeaveTrace) := xs.length

end Libp2p.CtlPrune.ARM64
