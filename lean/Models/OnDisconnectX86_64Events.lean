import Models.OnDisconnectX86_64Entry

namespace Libp2p.OnDisconnect.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩,
   ⟨c.base+4,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+9,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+14,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+19,5,none,some ((c.frame+56),8)⟩]

def preparePeerEvents (c : Call) : List Observation :=
  [⟨c.base+24,5,none,none⟩]

def readPeerEvents (c : Call) : List Observation :=
  [⟨c.base+34,5,some ((c.frame+48),8),none⟩]

def getPeerEvents (c : Call) : List Observation :=
  [⟨c.base+49,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+54,3,none,none⟩]

def getPrimaryEvents (c : Call) : List Observation :=
  [⟨c.base+57,4,some ((c.a.peer+8),8),none⟩,
   ⟨c.base+61,7,none,none⟩,
   ⟨c.base+68,4,none,none⟩,
   ⟨c.base+72,7,some ((c.a.state+1296),8),none⟩,
   ⟨c.base+79,3,none,none⟩]

def savePrimaryEvents (c : Call) : List Observation :=
  [⟨c.base+82,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+87,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+92,3,some ((c.a.input),8),none⟩]

def setKeyEvents (c : Call) : List Observation :=
  [⟨c.base+95,4,none,none⟩,
   ⟨c.base+99,4,none,none⟩,
   ⟨c.base+103,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+108,7,none,none⟩,
   ⟨c.base+115,5,none,some ((c.frame+40),8)⟩]

def findArgsEvents (c : Call) : List Observation :=
  [⟨c.base+120,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+125,5,none,none⟩,
   ⟨c.base+130,5,none,none⟩]

def readOtherEvents (c : Call) : List Observation :=
  [⟨c.base+140,5,some ((c.frame+80),8),none⟩]

def useFirstEvents (c : Call) : List Observation :=
  [⟨c.base+151,5,some ((c.frame+72),8),none⟩]

def closeArgsEvents (c : Call) : List Observation :=
  [⟨c.base+156,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+161,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+166,5,none,none⟩,
   ⟨c.base+171,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+176,5,some ((c.frame+32),8),none⟩]

def readAgainEvents (c : Call) : List Observation :=
  [⟨c.base+186,5,some ((c.frame+80),8),none⟩]

def absentEvents (c : Call) : List Observation :=
  [⟨c.base+39,4,none,none⟩,
   ⟨c.base+43,6,none,none⟩]

def chooseEvents (c : Call) : List Observation :=
  [⟨c.base+145,4,none,none⟩,
   ⟨c.base+149,2,none,none⟩]

def repeatCloseEvents (c : Call) : List Observation :=
  [⟨c.base+191,4,none,none⟩,
   ⟨c.base+195,2,none,none⟩]


end Libp2p.OnDisconnect.X86_64
