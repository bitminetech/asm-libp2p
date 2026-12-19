import Models.CtlPruneBytes
import Models.CtlPruneX86_64Loop

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

def limitEvents (c : Call) : List Observation :=
  [⟨c.base+260,5,some ((c.frame+64),8),none⟩,
   ⟨c.base+265,7,none,none⟩,
   ⟨c.base+272,6,none,none⟩]

def startEvents (c : Call) : List Observation :=
  [⟨c.base+278,5,some ((c.frame+56),8),none⟩,
   ⟨c.base+283,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+288,4,some ((c.a.request+16),8),none⟩,
   ⟨c.base+292,5,some ((c.frame+24),8),none⟩,
   ⟨c.base+297,5,some ((c.frame+32),8),none⟩]

def doneEvents (c : Call) : List Observation :=
  [⟨c.base+302,3,none,none⟩,
   ⟨c.base+305,6,none,none⟩]

def usedEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+311,3,some ((c.a.topic i),8),none⟩,
   ⟨c.base+314,3,none,none⟩,
   ⟨c.base+317,2,none,none⟩]

def sizeEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+319,4,some ((c.a.topic i+16),8),none⟩,
   ⟨c.base+323,3,none,none⟩,
   ⟨c.base+326,2,none,none⟩]

def matchStartEvents (c : Call) : List Observation :=
  [⟨c.base+328,4,none,none⟩,
   ⟨c.base+332,2,none,none⟩]

def matchedEvents (c : Call) : List Observation :=
  [⟨c.base+334,3,none,none⟩,
   ⟨c.base+337,2,none,none⟩]

def letterEvents (c : Call) (i j : Nat) : List Observation :=
  [⟨c.base+339,5,some ((c.a.cursor (fields c.a.q).start + word j),1),none⟩,
   ⟨c.base+344,5,some ((c.a.topic i+32+word j),1),none⟩,
   ⟨c.base+349,3,none,none⟩,
   ⟨c.base+352,2,none,none⟩]

def sameEvents (c : Call) : List Observation :=
  [⟨c.base+354,4,none,none⟩,
   ⟨c.base+358,2,none,none⟩]

def skipEvents (c : Call) : List Observation :=
  [⟨c.base+360,4,none,none⟩,
   ⟨c.base+364,7,none,none⟩,
   ⟨c.base+371,4,none,none⟩,
   ⟨c.base+375,2,none,none⟩]

def selectEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+377,5,none,some ((c.frame+32),8)⟩,
   ⟨c.base+382,3,some ((c.a.cell i),8),none⟩,
   ⟨c.base+385,4,none,none⟩,
   ⟨c.base+389,2,none,none⟩]

def removeEvents (c : Call) : List Observation :=
  [⟨c.base+391,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+396,4,none,none⟩,
   ⟨c.base+400,4,none,none⟩,
   ⟨c.base+404,5,none,some ((c.frame-8),8)⟩]

def timeoutEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+409,5,some ((c.frame+32),8),none⟩,
   ⟨c.base+414,5,some ((c.frame+16),8),none⟩,
   ⟨c.base+419,4,some ((c.a.request+32),8),none⟩,
   ⟨c.base+423,5,some ((c.frame+72),8),none⟩,
   ⟨c.base+428,4,some ((c.a.cell i+16),8),none⟩,
   ⟨c.base+432,3,none,none⟩,
   ⟨c.base+435,2,none,none⟩]

def extendEvents (c : Call) (i : Nat) : List Observation :=
  [⟨c.base+437,4,none,some ((c.a.cell i+16),8)⟩]

def restoreEvents (c : Call) : List Observation :=
  [⟨c.base+441,2,none,none⟩,
   ⟨c.base+443,7,none,none⟩,
   ⟨c.base+450,1,some ((c.stack),8),none⟩]


def compareEvents (c : Call) (i : Nat) : Nat → Nat → List Observation
  | 0, _ => matchedEvents c
  | left+1, j => matchedEvents c ++ letterEvents c i j ++
      (if inputByte c.a.q j = rowByte c.a.q i j then
        sameEvents c ++ compareEvents c i left (j+1) else [])

def rowEvents (c : Call) (i : Nat) :=
  doneEvents c ++ usedEvents c i ++
  (if (c.a.q.row i).mesh.departure.used = 0 then [] else
    sizeEvents c i ++
    if (c.a.q.row i).name.length = (fields c.a.q).size.toNat then
      matchStartEvents c ++ compareEvents c i (fields c.a.q).size.toNat 0
    else [])

def walkEvents (c : Call) : Nat → Nat → List Observation
  | 0, _ => doneEvents c
  | left+1, i => rowEvents c i ++
      if hit c.a.q i then [] else skipEvents c ++ walkEvents c left (i+1)

def lookupEvents (c : Call) := limitEvents c ++
  if usable c.a.q then startEvents c ++ walkEvents c c.a.q.count 0 else []

end Libp2p.CtlPrune.X86_64
