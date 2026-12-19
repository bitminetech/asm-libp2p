import Models.CtlPruneX86_64Entry

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,7,none,none⟩,
   ⟨c.base+7,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+12,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+17,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+22,3,some ((c.a.request),8),none⟩,
   ⟨c.base+25,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+30,4,some ((c.a.request+8),8),none⟩,
   ⟨c.base+34,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+39,9,none,some ((c.frame+56),8)⟩,
   ⟨c.base+48,9,none,some ((c.frame+64),8)⟩,
   ⟨c.base+57,4,some ((c.a.request+24),8),none⟩,
   ⟨c.base+61,5,none,some ((c.frame+72),8)⟩]

def prepareEvents (c : Call) : List Observation :=
  [⟨c.base+66,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+71,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+76,3,none,none⟩,
   ⟨c.base+79,4,none,none⟩,
   ⟨c.base+83,4,none,none⟩,
   ⟨c.base+87,5,none,some ((c.frame+80),8)⟩,
   ⟨c.base+92,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+97,5,none,none⟩,
   ⟨c.base+102,5,none,some ((c.frame-8),8)⟩]


end Libp2p.CtlPrune.X86_64
