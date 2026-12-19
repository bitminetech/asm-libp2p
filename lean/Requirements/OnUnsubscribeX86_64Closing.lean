import Models.OnUnsubscribeX86_64Calls

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

abbrev saved := ScoreMeshLeave.X86_64.saved

def ABI (s t : Cpu) := t.rip = ret s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ saved t = saved s

end Libp2p.OnUnsubscribe.X86_64
