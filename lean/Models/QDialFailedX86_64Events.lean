import Models.QDialFailedX86_64Entry

namespace Libp2p.QDialFailed.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩,
   ⟨c.base+4,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+9,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+14,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+19,5,none,some ((c.frame+56),8)⟩]

def searchArgsEvents (c : Call) : List Observation :=
  [⟨c.base+24,5,none,none⟩]

def loadOffsetEvents (c : Call) : List Observation :=
  [⟨c.base+34,5,some ((c.frame+48),8),none⟩]

def connectionEvents (c : Call) : List Observation :=
  [⟨c.base+45,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+50,3,none,none⟩]

def flagWordEvents (c : Call) : List Observation :=
  [⟨c.base+53,4,some ((c.a.connection+8),8),none⟩,
   ⟨c.base+57,7,none,none⟩]

def headerEvents (c : Call) : List Observation :=
  [⟨c.base+70,3,some ((c.a.connection),8),none⟩,
   ⟨c.base+73,4,none,none⟩]

def reasonArgsEvents (c : Call) : List Observation :=
  [⟨c.base+83,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+88,4,none,none⟩,
   ⟨c.base+92,5,none,none⟩]

def teardownArgsEvents (c : Call) : List Observation :=
  [⟨c.base+102,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+107,5,none,none⟩,
   ⟨c.base+112,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+117,5,some ((c.frame+32),8),none⟩]

def releaseArgsEvents (c : Call) : List Observation :=
  [⟨c.base+127,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+132,5,none,none⟩]

def missEvents (c : Call) : List Observation :=
  [⟨c.base+39,4,none,none⟩,
   ⟨c.base+43,2,none,none⟩]

def transportEvents (c : Call) : List Observation :=
  [⟨c.base+64,4,none,none⟩,
   ⟨c.base+68,2,none,none⟩]

def inactiveEvents (c : Call) : List Observation :=
  [⟨c.base+77,4,none,none⟩,
   ⟨c.base+81,2,none,none⟩]


end Libp2p.QDialFailed.X86_64
