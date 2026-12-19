import Models.ConnTeardownX86_64Search
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.ConnTeardown.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)


def testPeerEvents (c : Call) := peerValueEvents c ++ unboundEvents c
def lookupEvents (c : Call) :=
  detachEvents c ++ queryEvents c ++ recordOffsetEvents c ++ peerPointerEvents c ++ rememberPeerEvents c ++ primaryOffsetEvents c
def initiateEvents (c : Call) := secondaryEvents c ++ seekArgsEvents c ++ searchCallEvents c
def selectEvents (c : Call) := answerEvents c ++ noOtherEvents c

end Libp2p.ConnTeardown.X86_64
