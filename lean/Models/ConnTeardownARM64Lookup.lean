import Models.ConnTeardownARM64Search

namespace Libp2p.ConnTeardown.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)


def testPeerEvents (c : Call) := peerValueEvents c ++ unboundEvents c
def lookupEvents (c : Call) :=
  detachEvents c ++ queryEvents c ++ recordOffsetEvents c ++ peerPointerEvents c ++ rememberPeerEvents c ++ primaryOffsetEvents c
def initiateEvents (c : Call) := secondaryEvents c ++ seekArgsEvents c ++ searchCallEvents c
def selectEvents (c : Call) := answerEvents c ++ noOtherEvents c

end Libp2p.ConnTeardown.ARM64
