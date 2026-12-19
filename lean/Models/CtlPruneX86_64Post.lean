import Models.CtlPruneX86_64Scan

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def testEvents (c : Call) : List Observation :=
  [⟨c.base+107,5,some ((c.frame+80),8),none⟩,
   ⟨c.base+112,4,none,none⟩,
   ⟨c.base+116,6,none,none⟩]

def advanceEvents (c : Call) : List Observation :=
  [⟨c.base+122,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+127,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+132,5,some ((c.frame+120),8),none⟩,
   ⟨c.base+137,4,none,none⟩,
   ⟨c.base+141,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+146,3,none,none⟩,
   ⟨c.base+149,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+154,5,some ((c.frame+88),8),none⟩,
   ⟨c.base+159,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+164,5,some ((c.frame+104),8),none⟩]


end Libp2p.CtlPrune.X86_64
