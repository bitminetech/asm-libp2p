import Models.OnUnsubscribeRISCV64Entry
noncomputable section

namespace Libp2p.OnUnsubscribe.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def leadEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some ((c.frame+8),8)),
   event c.base 2 (some ((c.frame+16),8)),
   event c.base 3 (some ((c.frame+112),8))]

def startEvents (c : Call) : List Observation :=
  [event c.base 4 (some ((c.a.input+16),8)),
   event c.base 5,
   event c.base 6 (some ((c.a.state+1352),8)),
   event c.base 7 (some ((c.a.state+1344),8)),
   event c.base 8,
   event c.base 9]

def doneEvents (c : Call) : List Observation :=
  [event c.base 10]

def usedEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 11 (some ((c.a.topic i),8)),
   event c.base 12]

def sizeEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 13 (some ((c.a.topic i+16),8)),
   event c.base 14]

def matchStartEvents (c : Call) : List Observation :=
  [event c.base 15,
   event c.base 16]

def matchedEvents (c : Call) : List Observation :=
  [event c.base 17]

def letterEvents (c : Call) (i j : Nat) : List Observation :=
  [event c.base 18,
   event c.base 19 (some ((c.a.cursor j),1)),
   event c.base 20,
   event c.base 21 (some ((c.a.topic i+32+word j),1)),
   event c.base 22]

def sameEvents (c : Call) : List Observation :=
  [event c.base 23,
   event c.base 24]

def skipEvents (c : Call) : List Observation :=
  [event c.base 25,
   event c.base 26,
   event c.base 27,
   event c.base 28]

def selectEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 29 (some ((c.a.topic i+8),8)),
   event c.base 30,
   event c.base 31]

def flagEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 32,
   event c.base 33 (some ((c.a.topic i+8),8))]

def prepareEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 32,
   event c.base 33 (some ((c.a.topic i+8),8)),
   event c.base 34 (some ((c.frame+24),8)),
   event c.base 35 (some ((c.frame+88),8)),
   event c.base 36 (some ((c.frame+16),8)),
   event c.base 37,
   event c.base 38 (some ((c.frame+72),8)),
   event c.base 39 (some ((c.a.state+1328),8)),
   event c.base 40 (some ((c.frame+56),8)),
   event c.base 41 (some ((c.a.state+1336),8)),
   event c.base 42 (some ((c.frame+64),8)),
   event c.base 43 (some ((c.a.state+1352),8)),
   event c.base 44,
   event c.base 45 (some ((c.frame+40),8)),
   event c.base 46 (some ((c.a.state+1360),8)),
   event c.base 47,
   event c.base 48,
   event c.base 49,
   event c.base 50 (some ((c.frame+112),8)),
   event c.base 51 (some ((c.a.now),8)),
   event c.base 52 (some ((c.frame+96),8)),
   event c.base 53 (some ((c.a.state+840),8)),
   event c.base 54 (some ((c.frame+104),8)),
   event c.base 55]

def moreEvents (c : Call) : List Observation :=
  [event c.base 56]

def memberEvents (c : Call) (i j : Nat) : List Observation :=
  [event c.base 57 (some ((c.a.cell i j),8)),
   event c.base 58,
   event c.base 59]

def pruneEvents (c : Call) : List Observation :=
  [event c.base 60 (some ((c.frame+32),8)),
   event c.base 61 (some ((c.frame+48),8)),
   event c.base 62 (some ((c.frame+80),8)),
   event c.base 63 (some ((c.frame+16),8)),
   event c.base 64,
   event c.base 65]

def leaveEvents (c : Call) : List Observation :=
  [event c.base 66,
   event c.base 67,
   event c.base 68,
   event c.base 69,
   event c.base 70,
   event c.base 71,
   event c.base 72,
   event c.base 73,
   event c.base 74,
   event c.base 75,
   event c.base 76,
   event c.base 77 (some ((c.frame+32),8)),
   event c.base 78 (some ((c.frame+24),8)),
   event c.base 79,
   event c.base 80 (some ((c.frame+16),8)),
   event c.base 81,
   event c.base 82]

def recoverEvents (c : Call) : List Observation :=
  [event c.base 83 (some ((c.frame+32),8)),
   event c.base 84 (some ((c.frame+48),8)),
   event c.base 85 (some ((c.frame+80),8))]

def nextEvents (c : Call) : List Observation :=
  [event c.base 86 (some ((c.frame+40),8)),
   event c.base 87,
   event c.base 88,
   event c.base 89,
   event c.base 90]

def sendEvents (c : Call) : List Observation :=
  [event c.base 91 (some ((c.frame+80),8)),
   event c.base 92 (some ((c.frame+88),8)),
   event c.base 93 (some ((c.frame+96),8)),
   event c.base 94 (some ((c.frame+16),8)),
   event c.base 95,
   event c.base 96]

def tidyEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 97 (some ((c.frame+24),8)),
   event c.base 98 (some ((c.a.topic i+8),8)),
   event c.base 99 (some ((c.a.topic i+312),8)),
   event c.base 100,
   event c.base 101 (some ((c.a.topic i+288),8)),
   event c.base 102,
   event c.base 103 (some ((c.a.topic i+296),8)),
   event c.base 104,
   event c.base 105]

def clearEvents (c : Call) (i : Nat) : List Observation :=
  [event c.base 106 (some ((c.a.topic i),8))]

def restoreEvents (c : Call) : List Observation :=
  [event c.base 107,
   event c.base 108 (some ((c.frame+8),8)),
   event c.base 109,
   event c.base 110]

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

end Libp2p.OnUnsubscribe.RISCV64
