import Models.OnUnsubscribeX86_64Entry

namespace Libp2p.OnUnsubscribe.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def leadEvents (c : Call) : List Observation :=
  [⟨c.base,7,none,none⟩,
   ⟨c.base+7,5,none,some ((c.frame+16),8)⟩,
   ⟨c.base+12,5,none,some ((c.frame+112),8)⟩]

def startEvents (c : Call) : List Observation :=
  [⟨c.base+17,4,some ((c.a.input+16),8),none⟩,
   ⟨c.base+21,4,none,none⟩,
   ⟨c.base+25,7,some ((c.a.state+1352),8),none⟩,
   ⟨c.base+32,7,some ((c.a.state+1344),8),none⟩,
   ⟨c.base+39,2,none,none⟩]

def doneEvents (c : Call) : List Observation :=
  [⟨c.base+41,3,none,none⟩,
   ⟨c.base+44,6,none,none⟩]

def usedEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+50,3,some ((c.a.topic i),8),none⟩,
   ⟨c.base+53,3,none,none⟩,
   ⟨c.base+56,2,none,none⟩]

def sizeEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+58,4,some ((c.a.topic i+16),8),none⟩,
   ⟨c.base+62,3,none,none⟩,
   ⟨c.base+65,2,none,none⟩]

def matchStartEvents (c : Call) : List Observation :=
  [⟨c.base+67,4,none,none⟩,
   ⟨c.base+71,2,none,none⟩]

def matchedEvents (c : Call) : List Observation :=
  [⟨c.base+73,3,none,none⟩,
   ⟨c.base+76,2,none,none⟩]

def letterEvents (c : Call) (i j : Nat) : List Observation :=
  [⟨c.base+78,5,some ((c.a.cursor j),1),none⟩,
   ⟨c.base+83,5,some ((c.a.topic i+32+word j),1),none⟩,
   ⟨c.base+88,3,none,none⟩,
   ⟨c.base+91,2,none,none⟩]

def sameEvents (c : Call) : List Observation :=
  [⟨c.base+93,4,none,none⟩,
   ⟨c.base+97,2,none,none⟩]

def skipEvents (c : Call) : List Observation :=
  [⟨c.base+99,4,none,none⟩,
   ⟨c.base+103,7,none,none⟩,
   ⟨c.base+110,4,none,none⟩,
   ⟨c.base+114,2,none,none⟩]

def selectEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+116,4,some ((c.a.topic i+8),8),none⟩,
   ⟨c.base+120,6,none,none⟩,
   ⟨c.base+126,6,none,none⟩]

def flagEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+132,4,none,none⟩,
   ⟨c.base+136,4,none,some ((c.a.topic i+8),8)⟩]

def prepareEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+132,4,none,none⟩,
   ⟨c.base+136,4,none,some ((c.a.topic i+8),8)⟩,
   ⟨c.base+140,5,none,some ((c.frame+24),8)⟩,
   ⟨c.base+145,5,none,some ((c.frame+88),8)⟩,
   ⟨c.base+150,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+155,3,none,none⟩,
   ⟨c.base+158,5,none,some ((c.frame+72),8)⟩,
   ⟨c.base+163,7,some ((c.a.state+1328),8),none⟩,
   ⟨c.base+170,5,none,some ((c.frame+56),8)⟩,
   ⟨c.base+175,7,some ((c.a.state+1336),8),none⟩,
   ⟨c.base+182,5,none,some ((c.frame+64),8)⟩,
   ⟨c.base+187,7,some ((c.a.state+1352),8),none⟩,
   ⟨c.base+194,4,none,none⟩,
   ⟨c.base+198,5,none,some ((c.frame+40),8)⟩,
   ⟨c.base+203,7,some ((c.a.state+1360),8),none⟩,
   ⟨c.base+210,3,none,none⟩,
   ⟨c.base+213,4,none,none⟩,
   ⟨c.base+217,3,none,none⟩,
   ⟨c.base+220,5,some ((c.frame+112),8),none⟩,
   ⟨c.base+225,3,some ((c.a.now),8),none⟩,
   ⟨c.base+228,5,none,some ((c.frame+96),8)⟩,
   ⟨c.base+233,7,some ((c.a.state+840),8),none⟩,
   ⟨c.base+240,5,none,some ((c.frame+104),8)⟩,
   ⟨c.base+245,2,none,none⟩]

def moreEvents (c : Call) : List Observation :=
  [⟨c.base+247,3,none,none⟩,
   ⟨c.base+250,2,none,none⟩]

def memberEvents (c : Call) (i j : Nat) : List Observation :=
  [⟨c.base+252,3,some ((c.a.cell i j),8),none⟩,
   ⟨c.base+255,4,none,none⟩,
   ⟨c.base+259,2,none,none⟩]

def pruneEvents (c : Call) : List Observation :=
  [⟨c.base+261,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+266,5,none,some ((c.frame+48),8)⟩,
   ⟨c.base+271,5,none,some ((c.frame+80),8)⟩,
   ⟨c.base+276,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+281,5,none,none⟩,
   ⟨c.base+286,5,none,some ((c.frame-8),8)⟩]

def leaveEvents (c : Call) : List Observation :=
  [⟨c.base+291,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+296,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+301,5,none,none⟩,
   ⟨c.base+306,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+311,7,none,none⟩,
   ⟨c.base+318,5,none,some ((c.frame-8),8)⟩]

def recoverEvents (c : Call) : List Observation :=
  [⟨c.base+323,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+328,5,some ((c.frame+48),8),none⟩,
   ⟨c.base+333,5,some ((c.frame+80),8),none⟩]

def nextEvents (c : Call) : List Observation :=
  [⟨c.base+338,5,some ((c.frame+40),8),none⟩,
   ⟨c.base+343,4,none,none⟩,
   ⟨c.base+347,4,none,none⟩,
   ⟨c.base+351,2,none,none⟩]

def sendEvents (c : Call) : List Observation :=
  [⟨c.base+353,9,none,some ((c.frame+80),8)⟩,
   ⟨c.base+362,9,none,some ((c.frame+88),8)⟩,
   ⟨c.base+371,9,none,some ((c.frame+96),8)⟩,
   ⟨c.base+380,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+385,5,none,none⟩,
   ⟨c.base+390,5,none,some ((c.frame-8),8)⟩]

def tidyEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+395,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+400,4,some ((c.a.topic i+8),8),none⟩,
   ⟨c.base+404,7,some ((c.a.topic i+312),8),none⟩,
   ⟨c.base+411,7,some ((c.a.topic i+288),8),none⟩,
   ⟨c.base+418,7,some ((c.a.topic i+296),8),none⟩,
   ⟨c.base+425,2,none,none⟩]

def clearEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+427,7,none,some ((c.a.topic i),8)⟩]

def restoreEvents (c : Call) : List Observation :=
  [⟨c.base+434,2,none,none⟩,
   ⟨c.base+436,7,none,none⟩,
   ⟨c.base+443,1,some ((c.stack),8),none⟩]

def compareEvents (c : Call) (i : Nat) : Nat → Nat → List Observation
  | 0, _ => matchedEvents c
  | left+1, j => matchedEvents c ++ letterEvents c i j ++
      (if inputByte c.a.q j = rowByte c.a.q i j then
        sameEvents c ++ compareEvents c i left (j+1) else [])

def rowEvents (c : Call) (i : Nat) :=
  doneEvents c ++ usedEvents c i ++
  (if (c.a.q.topic i).used = 0 then [] else
    sizeEvents c i ++
    if (c.a.q.topic i).name.length = c.a.q.name.length then
      matchStartEvents c ++ compareEvents c i c.a.q.name.length 0
    else [])

def walkEvents (c : Call) : Nat → Nat → List Observation
  | 0, _ => doneEvents c
  | left+1, i => rowEvents c i ++
      if hit c.a.q i then [] else skipEvents c ++ walkEvents c left (i+1)

def lookupEvents (c : Call) := startEvents c ++ walkEvents c c.a.q.count 0

end Libp2p.OnUnsubscribe.X86_64
