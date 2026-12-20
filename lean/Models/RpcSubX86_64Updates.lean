import Models.RpcSubX86_64Events
import Models.RpcSubX86_64Entry

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


def readBitEvents (c : Call) : List Observation :=
  [⟨c.base+789,5,some ((c.frame+72),8),none⟩]

def readIndexEvents (c : Call) : List Observation :=
  [⟨c.base+804,8,some ((c.frame+464),8),none⟩]

def initRowEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+822,5,some ((c.frame+104),8),none⟩,
   ⟨c.base+827,7,none,none⟩,
   ⟨c.base+834,3,none,some ((x),8)⟩,
   ⟨c.base+837,7,none,none⟩,
   ⟨c.base+844,4,none,some ((x+8),8)⟩,
   ⟨c.base+848,8,some ((c.frame+128),8),none⟩,
   ⟨c.base+856,4,none,some ((x+16),8)⟩,
   ⟨c.base+860,8,some ((c.frame+200),8),none⟩,
   ⟨c.base+868,4,none,some ((x+24),8)⟩]

def startClearEvents (c : Call) : List Observation :=
  [⟨c.base+872,3,none,none⟩,
   ⟨c.base+875,4,none,none⟩,
   ⟨c.base+879,7,none,none⟩]

def clearWordEvents (c : Call) (y : Word) : List Observation :=
  [⟨c.base+886,3,none,some ((y),8)⟩,
   ⟨c.base+889,4,none,none⟩,
   ⟨c.base+893,4,none,none⟩]

def startPublishEvents (c : Call) : List Observation :=
  [⟨c.base+903,3,none,none⟩,
   ⟨c.base+906,4,none,none⟩,
   ⟨c.base+910,8,none,none⟩,
   ⟨c.base+918,8,some ((c.frame+128),8),none⟩]

def addOneEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+951,5,some ((c.frame+104),8),none⟩,
   ⟨c.base+956,7,some ((x+312),8),none⟩,
   ⟨c.base+963,4,none,none⟩,
   ⟨c.base+967,7,none,some ((x+312),8)⟩]

def setFlagsEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+974,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+979,3,some ((x),8),none⟩,
   ⟨c.base+982,4,none,none⟩,
   ⟨c.base+986,5,some ((c.frame+80),8),none⟩,
   ⟨c.base+991,3,none,none⟩,
   ⟨c.base+994,4,none,none⟩,
   ⟨c.base+998,3,none,some ((x),8)⟩]

def meshBitEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1006,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+1011,3,some ((x),8),none⟩,
   ⟨c.base+1014,4,none,none⟩]

def removeArgsEvents (c : Call) : List Observation :=
  [⟨c.base+1024,5,some ((c.frame+104),8),none⟩,
   ⟨c.base+1029,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+1034,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+1039,7,none,none⟩]

def dropFanoutEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+1051,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+1056,5,some ((c.frame+104),8),none⟩,
   ⟨c.base+1061,3,some ((x),8),none⟩,
   ⟨c.base+1064,3,none,none⟩,
   ⟨c.base+1067,4,none,none⟩,
   ⟨c.base+1071,4,none,none⟩,
   ⟨c.base+1075,7,some ((y+296),8),none⟩,
   ⟨c.base+1082,3,none,none⟩,
   ⟨c.base+1085,7,none,some ((y+296),8)⟩,
   ⟨c.base+1092,4,none,none⟩,
   ⟨c.base+1096,3,none,some ((x),8)⟩]

def dropSubscriberEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1099,7,some ((x+312),8),none⟩,
   ⟨c.base+1106,4,none,none⟩,
   ⟨c.base+1110,7,none,some ((x+312),8)⟩]

def checkUnusedEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1117,4,some ((x+8),8),none⟩,
   ⟨c.base+1121,7,some ((x+288),8),none⟩,
   ⟨c.base+1128,3,none,none⟩,
   ⟨c.base+1131,3,none,none⟩,
   ⟨c.base+1134,3,none,none⟩]

def releaseEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1143,3,none,some ((x),8)⟩]


end Libp2p.RpcSub.X86_64
