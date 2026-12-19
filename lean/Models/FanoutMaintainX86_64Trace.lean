import Models.FanoutMaintainX86_64Entry

namespace Libp2p.FanoutMaintain.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,4,none,none⟩,
   ⟨c.base+4,4,none,some ((c.frame),8)⟩,
   ⟨c.base+8,5,none,some ((c.frame+8),8)⟩,
   ⟨c.base+13,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+18,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+23,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+28,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+33,3,some ((c.a.transfer),8),none⟩,
   ⟨c.base+36,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+41,4,some ((c.a.transfer+48),8),none⟩,
   ⟨c.base+45,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+50,4,some ((c.a.transfer+40),8),none⟩,
   ⟨c.base+54,7,some ((c.a.topic+304),8),none⟩,
   ⟨c.base+61,4,some ((c.a.transfer+56),8),none⟩,
   ⟨c.base+65,3,none,none⟩,
   ⟨c.base+68,2,none,none⟩]

def expireEvents (c : Call) : List Observation :=
  [⟨c.base+70,7,none,some ((c.a.transfer),8)⟩,
   ⟨c.base+77,9,none,some ((c.frame+56),8)⟩,
   ⟨c.base+86,4,some ((c.a.topic+8),8),none⟩,
   ⟨c.base+90,7,some ((c.a.topic+312),8),none⟩,
   ⟨c.base+97,7,some ((c.a.topic+288),8),none⟩,
   ⟨c.base+104,2,none,none⟩]

def releaseEvents (c : Call) : List Observation :=
  [⟨c.base+106,7,none,some ((c.a.topic),8)⟩,
   ⟨c.base+113,2,none,none⟩]

def intakeEvents (c : Call) : List Observation :=
  [⟨c.base+115,5,none,some ((c.frame-8),8)⟩]

def resetEvents (c : Call) : List Observation :=
  [⟨c.base+120,4,some ((c.frame),8),none⟩,
   ⟨c.base+124,5,some ((c.frame+8),8),none⟩,
   ⟨c.base+129,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+134,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+139,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+144,3,some ((c.a.transfer),8),none⟩,
   ⟨c.base+147,7,none,some ((c.a.topic+296),8)⟩,
   ⟨c.base+154,4,some ((c.a.transfer+8),8),none⟩,
   ⟨c.base+158,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+163,3,none,none⟩]

def clearEvents (c : Call) (j : Nat) : List Observation :=
  [⟨c.base+166,3,none,none⟩,
   ⟨c.base+169,2,none,none⟩,
   ⟨c.base+171,3,some ((c.a.flags j),8),none⟩,
   ⟨c.base+174,4,none,none⟩,
   ⟨c.base+178,3,none,some ((c.a.flags j),8)⟩,
   ⟨c.base+181,3,none,none⟩,
   ⟨c.base+184,4,none,none⟩,
   ⟨c.base+188,2,none,none⟩]

def clearedEvents (c : Call) : List Observation :=
  [⟨c.base+166,3,none,none⟩,
   ⟨c.base+169,2,none,none⟩]

def rewindEvents (c : Call) : List Observation :=
  [⟨c.base+190,2,none,none⟩]

def keepEvents (c : Call) (j : Nat) : List Observation :=
  [⟨c.base+192,3,none,none⟩,
   ⟨c.base+195,2,none,none⟩,
   ⟨c.base+197,4,some ((c.a.item j),4),none⟩,
   ⟨c.base+201,4,none,none⟩,
   ⟨c.base+205,3,none,none⟩,
   ⟨c.base+208,3,some ((c.a.flags (((retained c.a.q)[j]?.getD 0)).toNat),8),none⟩,
   ⟨c.base+211,4,none,none⟩,
   ⟨c.base+215,3,none,some ((c.a.flags (((retained c.a.q)[j]?.getD 0)).toNat),8)⟩,
   ⟨c.base+218,4,none,none⟩,
   ⟨c.base+222,2,none,none⟩]

def keptEvents (c : Call) : List Observation :=
  [⟨c.base+192,3,none,none⟩,
   ⟨c.base+195,2,none,none⟩]

def capacityEvents (c : Call) : List Observation :=
  [⟨c.base+224,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+229,3,none,none⟩,
   ⟨c.base+232,6,none,none⟩]

def chooseEvents (c : Call) : List Observation :=
  [⟨c.base+238,3,none,none⟩,
   ⟨c.base+241,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+246,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+251,3,none,some ((c.a.transfer),8)⟩,
   ⟨c.base+254,8,none,some ((c.a.transfer+16),8)⟩,
   ⟨c.base+262,8,none,some ((c.a.transfer+24),8)⟩,
   ⟨c.base+270,5,none,some ((c.frame-8),8)⟩]

def setupEvents (c : Call) : List Observation :=
  [⟨c.base+275,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+280,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+285,3,some ((c.a.transfer),8),none⟩,
   ⟨c.base+288,9,none,some ((c.frame+64),8)⟩,
   ⟨c.base+297,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+302,5,none,none⟩,
   ⟨c.base+307,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+312,5,none,some ((c.frame-8),8)⟩]

def compareEvents (c : Call) : List Observation :=
  [⟨c.base+317,4,some ((c.frame),8),none⟩,
   ⟨c.base+321,5,some ((c.frame+8),8),none⟩,
   ⟨c.base+326,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+331,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+336,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+341,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+346,5,some ((c.frame+72),8),none⟩,
   ⟨c.base+351,3,none,none⟩,
   ⟨c.base+354,2,none,none⟩]

def lowerEvents (c : Call) : List Observation :=
  [⟨c.base+356,3,none,none⟩]

def resumeEvents (c : Call) : List Observation :=
  [⟨c.base+359,7,some ((c.a.topic+296),8),none⟩,
   ⟨c.base+366,3,none,none⟩,
   ⟨c.base+369,7,none,some ((c.a.topic+296),8)⟩,
   ⟨c.base+376,4,some ((c.a.transfer+8),8),none⟩,
   ⟨c.base+380,2,none,none⟩]

def visitEvents (c : Call) (j : Nat) : List Observation :=
  [⟨c.base+382,3,none,none⟩,
   ⟨c.base+385,2,none,none⟩,
   ⟨c.base+387,4,some ((c.a.item j),4),none⟩,
   ⟨c.base+391,4,none,none⟩,
   ⟨c.base+395,3,none,none⟩,
   ⟨c.base+398,3,some ((c.a.flags (permuted c.a.q j).toNat),8),none⟩,
   ⟨c.base+401,4,none,none⟩,
   ⟨c.base+405,3,none,some ((c.a.flags (permuted c.a.q j).toNat),8)⟩,
   ⟨c.base+408,4,none,none⟩,
   ⟨c.base+412,2,none,none⟩]

def stopEvents (c : Call) : List Observation :=
  [⟨c.base+382,3,none,none⟩,
   ⟨c.base+385,2,none,none⟩]

def restoreEvents (c : Call) : List Observation :=
  [⟨c.base+414,2,none,none⟩,
   ⟨c.base+416,4,none,none⟩,
   ⟨c.base+420,1,some ((c.stack),8),none⟩]

def drawEvents (c : Call) :=
  compareEvents c ++ (if (pool c.a.q).length < deficit c.a.q then lowerEvents c else []) ++
  resumeEvents c

def walkEvents (c : Call) (n : Nat) := (List.range n).flatMap (visitEvents c)

end Libp2p.FanoutMaintain.X86_64
