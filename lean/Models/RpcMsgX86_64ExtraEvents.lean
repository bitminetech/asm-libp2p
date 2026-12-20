import Models.RpcMsgX86_64Entry

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def locateRowEvents (c : Call) : List Observation :=
  [⟨c.base+538,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+543,7,some ((c.a.state+1344),8),none⟩,
   ⟨c.base+550,3,none,none⟩,
   ⟨c.base+553,7,none,none⟩,
   ⟨c.base+560,4,none,none⟩,
   ⟨c.base+564,3,none,none⟩]

def inspectRowEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+567,4,some ((x+8),8),none⟩,
   ⟨c.base+571,4,none,none⟩]

def readFlagEvents (c : Call) : List Observation :=
  [⟨c.base+585,5,some ((c.frame+88),8),none⟩]

def readLimitEvents (c : Call) : List Observation :=
  [⟨c.base+596,5,some ((c.frame+80),8),none⟩,
   ⟨c.base+601,7,some ((c.a.state+696),8),none⟩]

def scoreArgsEvents (c : Call) : List Observation :=
  [⟨c.base+613,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+618,3,some ((c.a.input),8),none⟩,
   ⟨c.base+621,5,none,some ((c.frame+96),8)⟩,
   ⟨c.base+626,8,some ((c.frame+464),8),none⟩,
   ⟨c.base+634,5,none,some ((c.frame+104),8)⟩,
   ⟨c.base+639,7,none,none⟩,
   ⟨c.base+646,5,none,some ((c.frame+112),8)⟩,
   ⟨c.base+651,5,none,none⟩]

def freeArgsEvents (c : Call) : List Observation :=
  [⟨c.base+666,7,some ((c.a.state+1424),8),none⟩,
   ⟨c.base+673,3,none,none⟩,
   ⟨c.base+676,7,some ((c.a.state+1432),8),none⟩,
   ⟨c.base+683,7,none,none⟩]

def checkRowEvents (c : Call) (ix : Nat) : List Observation :=
  [⟨c.base+700,3,some (((c.a.state+slot c.a.q ix)),8),none⟩,
   ⟨c.base+703,3,none,none⟩,
   ⟨c.base+706,4,none,none⟩]

def advanceRowEvents (c : Call) : List Observation :=
  [⟨c.base+716,4,none,none⟩,
   ⟨c.base+720,4,none,none⟩,
   ⟨c.base+724,4,none,none⟩]

def saveSlotEvents (c : Call) : List Observation :=
  [⟨c.base+730,5,none,some ((c.frame+96),8)⟩,
   ⟨c.base+735,4,none,none⟩,
   ⟨c.base+739,4,none,none⟩,
   ⟨c.base+743,3,none,none⟩,
   ⟨c.base+746,5,none,some ((c.frame+104),8)⟩]

def readSpaceEvents (c : Call) : List Observation :=
  [⟨c.base+751,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+756,3,some ((c.a.actions),8),none⟩,
   ⟨c.base+759,4,some ((c.a.actions+8),8),none⟩,
   ⟨c.base+763,4,some ((c.a.actions+16),8),none⟩,
   ⟨c.base+767,3,none,none⟩,
   ⟨c.base+770,3,none,none⟩]

def requiredEvents (c : Call) : List Observation :=
  [⟨c.base+773,8,some ((c.frame+128),8),none⟩,
   ⟨c.base+781,4,none,none⟩,
   ⟨c.base+785,4,none,none⟩,
   ⟨c.base+789,7,none,none⟩]

def allocArgsEvents (c : Call) : List Observation :=
  [⟨c.base+806,3,none,none⟩,
   ⟨c.base+809,8,none,some ((c.frame+480),8)⟩,
   ⟨c.base+817,8,none,some ((c.frame+488),8)⟩,
   ⟨c.base+825,3,none,none⟩,
   ⟨c.base+828,8,none,some ((c.frame+496),8)⟩,
   ⟨c.base+836,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+841,5,none,none⟩,
   ⟨c.base+846,8,none,none⟩]

def readOffEvents (c : Call) : List Observation :=
  [⟨c.base+859,8,some ((c.frame+472),8),none⟩]

def dataDestEvents (c : Call) : List Observation :=
  [⟨c.base+877,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+882,3,none,none⟩,
   ⟨c.base+885,5,some ((c.frame+80),8),none⟩]

def dataStartEvents (c : Call) : List Observation :=
  [⟨c.base+896,5,some ((c.frame+72),8),none⟩,
   ⟨c.base+901,3,none,none⟩]

def setHeaderEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+929,5,some ((c.frame+96),8),none⟩,
   ⟨c.base+934,5,some ((c.frame+104),8),none⟩,
   ⟨c.base+939,4,none,none⟩,
   ⟨c.base+943,7,none,none⟩,
   ⟨c.base+950,4,none,none⟩,
   ⟨c.base+954,3,none,none⟩,
   ⟨c.base+957,3,none,some ((x),8)⟩]

def setOwnerEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+960,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+965,3,some ((c.a.input),8),none⟩,
   ⟨c.base+968,4,none,some ((x+8),8)⟩,
   ⟨c.base+972,8,some ((c.frame+464),8),none⟩,
   ⟨c.base+980,4,none,some ((x+16),8)⟩]

def setBodyEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+984,8,some ((c.frame+472),8),none⟩,
   ⟨c.base+992,4,none,some ((x+24),8)⟩,
   ⟨c.base+996,5,some ((c.frame+80),8),none⟩,
   ⟨c.base+1001,4,none,some ((x+32),8)⟩]

def setTimeEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1005,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+1010,3,some ((c.a.now),8),none⟩,
   ⟨c.base+1013,4,none,some ((x+40),8)⟩]

def eraseFirstEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1017,7,none,none⟩,
   ⟨c.base+1024,4,none,some ((x+48),8)⟩,
   ⟨c.base+1028,4,none,some ((x+56),8)⟩,
   ⟨c.base+1032,4,none,some ((x+64),8)⟩]

def eraseLastEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1036,4,none,some ((x+72),8)⟩,
   ⟨c.base+1040,4,none,some ((x+80),8)⟩,
   ⟨c.base+1044,4,none,some ((x+88),8)⟩]

def updateCountEvents (c : Call) : List Observation :=
  [⟨c.base+1048,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+1053,8,some ((c.frame+496),8),none⟩,
   ⟨c.base+1061,4,none,some ((c.a.actions+16),8)⟩]

def startActionEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1065,8,some ((c.frame+480),8),none⟩,
   ⟨c.base+1073,8,some ((c.frame+488),8),none⟩,
   ⟨c.base+1081,3,none,some ((x),8)⟩,
   ⟨c.base+1084,7,none,none⟩,
   ⟨c.base+1091,4,none,some ((x+8),8)⟩]

def giveHandlesEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1095,5,some ((c.frame+104),8),none⟩,
   ⟨c.base+1100,4,none,some ((x+16),8)⟩,
   ⟨c.base+1104,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+1109,4,none,some ((x+24),8)⟩]

def giveBodyEvents (c : Call) (x : Word) : List Observation :=
  [⟨c.base+1113,8,some ((c.frame+472),8),none⟩,
   ⟨c.base+1121,4,none,some ((x+32),8)⟩,
   ⟨c.base+1125,5,some ((c.frame+80),8),none⟩,
   ⟨c.base+1130,4,none,some ((x+40),8)⟩,
   ⟨c.base+1134,8,some ((c.frame+128),8),none⟩,
   ⟨c.base+1142,4,none,some ((x+48),8)⟩]

def paddingEvents (c : Call) (x y : Word) : List Observation :=
  [⟨c.base+1146,3,none,none⟩,
   ⟨c.base+1149,7,none,none⟩,
   ⟨c.base+1156,4,none,none⟩,
   ⟨c.base+1160,3,none,some ((((y + x) - 8)),8)⟩]

def nameStartEvents (c : Call) : List Observation :=
  [⟨c.base+1163,3,none,none⟩,
   ⟨c.base+1166,4,none,none⟩,
   ⟨c.base+1170,8,none,none⟩,
   ⟨c.base+1178,8,some ((c.frame+128),8),none⟩]


end Libp2p.RpcMsg.X86_64
