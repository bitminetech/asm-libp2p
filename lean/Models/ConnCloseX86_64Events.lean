import Models.ConnCloseX86_64Entry

namespace Libp2p.ConnClose.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩,
   ⟨c.base+4,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+9,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+14,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+19,5,none,some ((c.frame+56),8)⟩]

def selectEvents (c : Call) : List Observation :=
  [⟨c.base+24,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+28,3,none,none⟩,
   ⟨c.base+31,3,some ((c.a.connection),8),none⟩,
   ⟨c.base+34,4,none,none⟩,
   ⟨c.base+38,4,none,none⟩]

def getSlotEvents (c : Call) : List Observation :=
  [⟨c.base+53,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+58,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+63,4,none,none⟩,
   ⟨c.base+67,3,some (((c.a.input + 8)),8),none⟩,
   ⟨c.base+70,3,none,none⟩]

def readGenEvents (c : Call) : List Observation :=
  [⟨c.base+73,3,some ((c.a.connection),8),none⟩,
   ⟨c.base+76,4,none,none⟩,
   ⟨c.base+80,4,none,none⟩]

def sevenEvents (c : Call) : List Observation :=
  [⟨c.base+84,7,none,none⟩]

def prepareMarkEvents (c : Call) : List Observation :=
  [⟨c.base+91,4,none,none⟩,
   ⟨c.base+95,3,none,none⟩]

def markEvents (c : Call) : List Observation :=
  [⟨c.base+98,3,none,some ((c.a.connection),8)⟩,
   ⟨c.base+101,5,none,none⟩]

def notifyArgsEvents (c : Call) : List Observation :=
  [⟨c.base+111,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+116,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+121,4,some ((c.a.input+8),8),none⟩,
   ⟨c.base+125,3,none,none⟩,
   ⟨c.base+128,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+133,5,none,none⟩]

def skipPhaseEvents (c : Call) : List Observation :=
  [⟨c.base+42,4,none,none⟩,
   ⟨c.base+46,2,none,none⟩]


end Libp2p.ConnClose.X86_64
