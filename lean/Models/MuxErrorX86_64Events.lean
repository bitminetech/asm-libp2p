import Models.MuxErrorX86_64Entry

namespace Libp2p.MuxError.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩,
   ⟨c.base+4,3,some ((c.a.input),8),none⟩,
   ⟨c.base+7,7,none,none⟩,
   ⟨c.base+14,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+19,5,none,some ((c.frame+24),8)⟩]

def prepareEvents (c : Call) : List Observation :=
  [⟨c.base+24,5,none,none⟩]


end Libp2p.MuxError.X86_64
