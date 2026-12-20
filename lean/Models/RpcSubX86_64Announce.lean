import Models.RpcSubX86_64Events
import Models.RpcSubX86_64Decoder

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def prepareNote (c : Call) := notifyArgsEvents c ++ notifyCallEvents c

end Libp2p.RpcSub.X86_64
