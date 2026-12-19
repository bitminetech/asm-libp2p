import Models.FanoutListX86_64Entry

namespace Libp2p.FanoutList.X86_64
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
   ⟨c.base+41,4,some ((c.a.transfer+16),8),none⟩,
   ⟨c.base+45,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+50,4,some ((c.a.transfer+40),8),none⟩,
   ⟨c.base+54,7,none,some ((c.a.topic+304),8)⟩,
   ⟨c.base+61,7,some ((c.a.topic+296),8),none⟩,
   ⟨c.base+68,3,none,none⟩,
   ⟨c.base+71,6,none,none⟩]

def chooseEvents (c : Call) : List Observation :=
  [⟨c.base+77,8,none,some ((c.a.transfer+16),8)⟩,
   ⟨c.base+85,5,none,some ((c.frame-8),8)⟩]

def setupEvents (c : Call) : List Observation :=
  [⟨c.base+90,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+95,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+100,3,some ((c.a.transfer),8),none⟩,
   ⟨c.base+103,9,none,some ((c.frame+64),8)⟩,
   ⟨c.base+112,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+117,5,none,none⟩,
   ⟨c.base+122,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+127,5,none,some ((c.frame-8),8)⟩]

def compareEvents (c : Call) : List Observation :=
  [⟨c.base+132,4,some ((c.frame),8),none⟩,
   ⟨c.base+136,5,some ((c.frame+8),8),none⟩,
   ⟨c.base+141,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+146,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+151,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+156,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+161,5,some ((c.frame+72),8),none⟩,
   ⟨c.base+166,3,none,none⟩,
   ⟨c.base+169,2,none,none⟩]

def lowerEvents (c : Call) : List Observation :=
  [⟨c.base+171,3,none,none⟩]

def resumeEvents (c : Call) : List Observation :=
  [⟨c.base+174,7,none,some ((c.a.topic+296),8)⟩,
   ⟨c.base+181,4,some ((c.a.transfer+8),8),none⟩,
   ⟨c.base+185,2,none,none⟩]

def visitEvents (c : Call) (j : Nat) : List Observation :=
  [⟨c.base+187,3,none,none⟩,
   ⟨c.base+190,2,none,none⟩,
   ⟨c.base+192,4,some ((c.a.item j),4),none⟩,
   ⟨c.base+196,4,none,none⟩,
   ⟨c.base+200,3,none,none⟩,
   ⟨c.base+203,3,some ((c.a.flags (permuted c.a.q j).toNat),8),none⟩,
   ⟨c.base+206,4,none,none⟩,
   ⟨c.base+210,3,none,some ((c.a.flags (permuted c.a.q j).toNat),8)⟩,
   ⟨c.base+213,4,none,none⟩,
   ⟨c.base+217,2,none,none⟩]

def stopEvents (c : Call) : List Observation :=
  [⟨c.base+187,3,none,none⟩,
   ⟨c.base+190,2,none,none⟩]

def publishEvents (c : Call) : List Observation :=
  [⟨c.base+219,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+224,3,none,some ((c.a.transfer),8)⟩,
   ⟨c.base+227,8,none,some ((c.a.transfer+16),8)⟩,
   ⟨c.base+235,10,none,none⟩,
   ⟨c.base+245,4,none,some ((c.a.transfer+32),8)⟩,
   ⟨c.base+249,5,none,some ((c.frame-8),8)⟩]

def restoreEvents (c : Call) : List Observation :=
  [⟨c.base+254,4,none,none⟩,
   ⟨c.base+258,1,some ((c.stack),8),none⟩]

def drawEvents (c : Call) :=
  compareEvents c ++ (if (pool c.a.q).length < c.a.q.degree then lowerEvents c else []) ++
  resumeEvents c

def walkEvents (c : Call) (n : Nat) := (List.range n).flatMap (visitEvents c)

end Libp2p.FanoutList.X86_64
