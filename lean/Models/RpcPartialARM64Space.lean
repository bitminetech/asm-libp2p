import Models.RpcPartialARM64Events
import Models.RpcPartialARM64Decoder

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def reservationEvents (c : Call) := actionArgsEvents c ++ reserveCallEvents c

end Libp2p.RpcPartial.ARM64
