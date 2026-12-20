import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def prepareNote (c : Call) := notifyArgsEvents c ++ notifyCallEvents c

end Libp2p.RpcSub.ARM64
