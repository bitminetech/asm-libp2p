import Models.OnDisconnectRISCV64Entry
noncomputable section

namespace Libp2p.OnDisconnect.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def leadEvents (c : Call) : List Observation :=
  [event c.base 0,
   event c.base 1 (some ((c.frame+8),8)),
   event c.base 2 (some ((c.frame+16),8)),
   event c.base 3 (some ((c.frame+24),8)),
   event c.base 4 (some ((c.frame+32),8)),
   event c.base 5 (some ((c.frame+56),8))]

def preparePeerEvents (c : Call) : List Observation :=
  [event c.base 6]

def readPeerEvents (c : Call) : List Observation :=
  [event c.base 8 (some ((c.frame+48),8))]

def getPeerEvents (c : Call) : List Observation :=
  [event c.base 10 (some ((c.frame+16),8)),
   event c.base 11]

def getPrimaryEvents (c : Call) : List Observation :=
  [event c.base 12 (some ((c.a.peer+8),8)),
   event c.base 13,
   event c.base 14,
   event c.base 15 (some ((c.a.state+1296),8)),
   event c.base 16]

def savePrimaryEvents (c : Call) : List Observation :=
  [event c.base 17 (some ((c.frame+72),8)),
   event c.base 18 (some ((c.frame+56),8)),
   event c.base 19 (some ((c.a.input),8))]

def setKeyEvents (c : Call) : List Observation :=
  [event c.base 20,
   event c.base 21,
   event c.base 22 (some ((c.frame+64),8)),
   event c.base 23,
   event c.base 24 (some ((c.frame+40),8))]

def findArgsEvents (c : Call) : List Observation :=
  [event c.base 25 (some ((c.frame+16),8)),
   event c.base 26,
   event c.base 27]

def readOtherEvents (c : Call) : List Observation :=
  [event c.base 29 (some ((c.frame+80),8))]

def useFirstEvents (c : Call) : List Observation :=
  [event c.base 31 (some ((c.frame+72),8))]

def closeArgsEvents (c : Call) : List Observation :=
  [event c.base 32 (some ((c.frame+48),8)),
   event c.base 33 (some ((c.frame+16),8)),
   event c.base 34,
   event c.base 35 (some ((c.frame+24),8)),
   event c.base 36 (some ((c.frame+32),8))]

def readAgainEvents (c : Call) : List Observation :=
  [event c.base 38 (some ((c.frame+80),8))]

def absentEvents (c : Call) : List Observation :=
  [event c.base 9]

def chooseEvents (c : Call) : List Observation :=
  [event c.base 30]

def repeatCloseEvents (c : Call) : List Observation :=
  [event c.base 39]


end Libp2p.OnDisconnect.RISCV64
