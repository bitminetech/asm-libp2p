import Models.ConnTeardownRISCV64Search
noncomputable section

namespace Libp2p.ConnTeardown.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def testPeerEvents (c : Call) := peerValueEvents c ++ unboundEvents c
def lookupEvents (c : Call) :=
  detachEvents c ++ queryEvents c ++ recordOffsetEvents c ++ peerPointerEvents c ++ rememberPeerEvents c ++ primaryOffsetEvents c
def initiateEvents (c : Call) := secondaryEvents c ++ seekArgsEvents c ++ searchCallEvents c
def selectEvents (c : Call) := answerEvents c ++ noOtherEvents c

end Libp2p.ConnTeardown.RISCV64
