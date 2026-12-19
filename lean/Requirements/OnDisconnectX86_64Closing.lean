import Models.OnDisconnectX86_64Entry

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

abbrev saved := ScoreMeshLeave.X86_64.saved

def ABI (s t : Cpu) := t.rip = ret s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧ saved t = saved s ∧ t.mxcsr &&& 0xffc0#32 = s.mxcsr &&& 0xffc0#32

def restoreEvents (c : Call) : List Observation :=
  [⟨c.base+197,7,none,none⟩,
   ⟨c.base+204,4,none,none⟩,
   ⟨c.base+208,1,some ((c.stack),8),none⟩]


end Libp2p.OnDisconnect.X86_64
