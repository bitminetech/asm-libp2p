import Models.QDialFailedHistory
import Models.QDialFailedARM64Sites

namespace Libp2p.QDialFailed.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def ReasonEnvironment (c : Call) (s : State) :=
  ∀ t : State, Same c s t.mem → t.status = .Running → ReasonSite c t →
    initial c.a s.mem (project c.a t.mem) →
    QReason.ARM64.Entry c.reason t

structure ReasonRun (c : Call) (t u : State) : Prop where
  entry : QReason.ARM64.Entry c.reason t
  site : ReasonSite c t
  ran : QReason.ARM64.Run c.reason t u


end Libp2p.QDialFailed.ARM64
