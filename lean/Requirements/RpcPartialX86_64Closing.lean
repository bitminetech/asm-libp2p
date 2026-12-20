import Models.ScoreMeshLeaveX86_64Contract
import Models.RpcPartialX86_64Entry

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

abbrev saved := ScoreMeshLeave.X86_64.saved

def ABI (s t : Cpu) := t.rip = ret s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ saved t = saved s ∧ t.mxcsr &&& 0xffc0#32 = s.mxcsr &&& 0xffc0#32

def restoreEvents (c : Call) : List Observation :=
  [⟨c.base+1009,7,none,none⟩,
   ⟨c.base+1016,7,none,none⟩,
   ⟨c.base+1023,1,some ((c.stack),8),none⟩]


def shortEvents (c : Call) : List Observation :=
  [⟨c.base+1016,7,none,none⟩,
   ⟨c.base+1023,1,some ((c.stack),8),none⟩]


end Libp2p.RpcPartial.X86_64
