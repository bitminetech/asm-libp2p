import Models.OnDialFailedX86_64Entry

namespace Libp2p.OnDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩,
   ⟨c.base+4,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+9,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+14,5,none,some ((c.frame+32),8)⟩]

def searchArgsEvents (c : Call) : List Observation :=
  [⟨c.base+19,5,none,none⟩]

def loadOffsetEvents (c : Call) : List Observation :=
  [⟨c.base+29,5,some ((c.frame+48),8),none⟩]

def connectionEvents (c : Call) : List Observation :=
  [⟨c.base+40,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+45,3,none,none⟩]

def flagWordEvents (c : Call) : List Observation :=
  [⟨c.base+48,4,some ((c.a.connection+8),8),none⟩,
   ⟨c.base+52,7,none,none⟩]

def headerEvents (c : Call) : List Observation :=
  [⟨c.base+65,3,some ((c.a.connection),8),none⟩,
   ⟨c.base+68,4,none,none⟩]

def teardownArgsEvents (c : Call) : List Observation :=
  [⟨c.base+84,7,none,none⟩,
   ⟨c.base+91,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+96,5,none,none⟩,
   ⟨c.base+101,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+106,5,some ((c.frame+32),8),none⟩]

def releaseArgsEvents (c : Call) : List Observation :=
  [⟨c.base+116,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+121,5,none,none⟩]

def missEvents (c : Call) : List Observation :=
  [⟨c.base+34,4,none,none⟩,
   ⟨c.base+38,2,none,none⟩]

def transportEvents (c : Call) : List Observation :=
  [⟨c.base+59,4,none,none⟩,
   ⟨c.base+63,2,none,none⟩]

def closingEvents (c : Call) : List Observation :=
  [⟨c.base+72,4,none,none⟩,
   ⟨c.base+76,2,none,none⟩]

def inactiveEvents (c : Call) : List Observation :=
  [⟨c.base+78,4,none,none⟩,
   ⟨c.base+82,2,none,none⟩]


end Libp2p.OnDialFailed.X86_64
