import Models.RpcPartialX86_64Events
import Models.RpcPartialX86_64Decoder

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)



def reservationEvents (c : Call) := actionArgsEvents c ++ reserveCallEvents c

end Libp2p.RpcPartial.X86_64
