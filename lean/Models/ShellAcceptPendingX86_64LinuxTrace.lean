import Models.ShellAcceptPendingX86_64LinuxBoundary
namespace Libp2p.ShellAcceptPending.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 66) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def saveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,1,none,some ((frame s+288),8)⟩,
   ⟨b+1,1,none,some ((frame s+280),8)⟩,
   ⟨b+2,2,none,some ((frame s+272),8)⟩,
   ⟨b+4,2,none,some ((frame s+264),8)⟩,
   ⟨b+6,2,none,some ((frame s+256),8)⟩,
   ⟨b+8,2,none,some ((frame s+248),8)⟩,
   ⟨b+10,7,none,none⟩,
   ⟨b+17,3,none,none⟩,
   ⟨b+20,3,none,none⟩]

def indexPath : List (Fin 66) := [9]
def indexTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+23,3,some ((indexPtr s),8),none⟩]

def roomPath : List (Fin 66) := [10, 11, 12, 13, 14]
def roomTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,4,some ((events s),8),none⟩,
   ⟨b+30,4,some ((events s+8),8),none⟩,
   ⟨b+34,4,some ((events s+16),8),none⟩,
   ⟨b+38,4,none,none⟩,
   ⟨b+42,6,none,none⟩]

def initPath : List (Fin 66) := [15, 16, 17, 18, 19]
def initTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+48,4,some ((events s+8),8),none⟩,
   ⟨b+52,4,some ((events s+16),8),none⟩,
   ⟨b+56,3,none,none⟩,
   ⟨b+59,7,none,none⟩,
   ⟨b+66,6,none,none⟩]

def testPath : List (Fin 66) := [20, 21, 22]
def testTrace (b : Word) (_s : Cpu) (slot : Word) : List Observation :=
  [⟨b+72,4,some ((slot),8),none⟩,
   ⟨b+76,4,none,none⟩,
   ⟨b+80,2,none,none⟩]

def advancePath : List (Fin 66) := [23, 24, 25]
def advanceTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+82,4,none,none⟩,
   ⟨b+86,4,none,none⟩,
   ⟨b+90,2,none,none⟩]

def fullPath : List (Fin 66) := [26]
def fullTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+92,5,none,none⟩]

def acceptPath : List (Fin 66) := [27, 28, 29, 30, 31, 32]
def acceptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+97,12,none,some ((frame s+176),8)⟩,
   ⟨b+109,3,none,none⟩,
   ⟨b+112,5,none,none⟩,
   ⟨b+117,8,none,none⟩,
   ⟨b+125,6,none,none⟩,
   ⟨b+131,5,none,none⟩]

def resultPath : List (Fin 66) := [33, 34]
def resultTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+138,3,none,none⟩,
   ⟨b+141,2,none,none⟩]

def optionPath : List (Fin 66) := [35, 36, 37, 38, 39, 40, 41, 42]
def optionTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+143,3,none,none⟩,
   ⟨b+146,12,none,some ((frame s+200),8)⟩,
   ⟨b+158,3,none,none⟩,
   ⟨b+161,5,none,none⟩,
   ⟨b+166,5,none,none⟩,
   ⟨b+171,6,none,none⟩,
   ⟨b+177,8,none,none⟩,
   ⟨b+185,5,none,none⟩]

def clearPath : List (Fin 66) := [43, 44, 45, 46, 47]
def clearTrace (b : Word) (_s : Cpu) (p : Word) : List Observation :=
  [⟨b+192,2,none,none⟩,
   ⟨b+194,4,none,some ((p+24),8)⟩,
   ⟨b+198,4,none,some ((p+32),8)⟩,
   ⟨b+202,4,none,some ((p+40),8)⟩,
   ⟨b+206,4,none,some ((p+48),8)⟩]

def addressPath : List (Fin 66) := [48, 49, 50, 51]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+210,5,none,none⟩,
   ⟨b+215,8,none,none⟩,
   ⟨b+223,4,none,none⟩,
   ⟨b+227,5,none,some ((link s),8)⟩]

def recordPath : List (Fin 66) := [52, 53, 54, 55, 56]
def recordTrace (b : Word) (s : Cpu) (slot p : Word) : List Observation :=
  [⟨b+232,4,none,some ((slot),8)⟩,
   ⟨b+236,7,none,some ((p),8)⟩,
   ⟨b+243,8,none,some ((p+8),8)⟩,
   ⟨b+251,4,none,some ((p+16),8)⟩,
   ⟨b+255,5,some ((events s+16),8),some ((events s+16),8)⟩]

def okPath : List (Fin 66) := [57]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+260,2,none,none⟩]

def leavePath : List (Fin 66) := [58, 59, 60, 61, 62, 63, 64, 65]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+262,7,none,none⟩,
   ⟨b+269,2,some ((frame s+248),8),none⟩,
   ⟨b+271,2,some ((frame s+256),8),none⟩,
   ⟨b+273,2,some ((frame s+264),8),none⟩,
   ⟨b+275,2,some ((frame s+272),8),none⟩,
   ⟨b+277,1,some ((frame s+280),8),none⟩,
   ⟨b+278,1,some ((frame s+288),8),none⟩,
   ⟨b+279,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellAcceptPending.X86_64.Linux
