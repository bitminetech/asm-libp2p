import Models.OnUnsubscribeX86_64Walk

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def tableEvents (c : Call) : List Observation :=
  [⟨c.base+140,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+145,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+150,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+155,3,none,none⟩,
   ⟨c.base+158,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+163,7,some ((c.a.state+1328),8),none⟩,
   ⟨c.base+170,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+175,7,some ((c.a.state+1336),8),none⟩,
   ⟨c.base+182,5,none,some ((c.frame+64),8)⟩]


def columnEvents (c : Call) : List Observation :=
  [⟨c.base+187,7,some ((c.a.state+1352),8),none⟩,
   ⟨c.base+194,4,none,none⟩,
   ⟨c.base+198,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+203,7,some ((c.a.state+1360),8),none⟩,
   ⟨c.base+210,3,none,none⟩,
   ⟨c.base+213,4,none,none⟩,
   ⟨c.base+217,3,none,none⟩]


def limitsEvents (c : Call) : List Observation :=
  [⟨c.base+220,5,some ((c.frame+112),8),none⟩,
   ⟨c.base+225,3,some ((c.a.now),8),none⟩,
   ⟨c.base+228,5,none,some ((c.frame+96),8)⟩,
   ⟨c.base+233,7,some ((c.a.state+840),8),none⟩,
   ⟨c.base+240,5,none,some ((c.frame+104),8)⟩,
   ⟨c.base+245,2,none,none⟩]


theorem setupEvents (c : Call) (i : Nat) : prepareEvents c i =
    flagEvents c i ++ tableEvents c ++ columnEvents c ++ limitsEvents c := by rfl

end Libp2p.OnUnsubscribe.X86_64
