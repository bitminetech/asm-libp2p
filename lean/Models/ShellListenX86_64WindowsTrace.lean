import Models.ShellListenX86_64WindowsBoundary
namespace Libp2p.ShellListen.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 95) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def resultPtrPath : List (Fin 95) := [9]
def resultPtrTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+23,3,none,none⟩]

def clearPath : List (Fin 95) := [10, 11, 12, 13, 14, 15]
def clearTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,2,none,none⟩,
   ⟨b+28,4,none,some ((result s),8)⟩,
   ⟨b+32,5,none,some ((result s+8),8)⟩,
   ⟨b+37,5,none,some ((result s+16),8)⟩,
   ⟨b+42,5,none,some ((result s+24),8)⟩,
   ⟨b+47,5,none,some ((result s+32),8)⟩]

def capacityPath : List (Fin 95) := [16, 17, 18]
def capacityTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+52,6,none,none⟩,
   ⟨b+58,5,some ((context s+32),8),none⟩,
   ⟨b+63,6,none,none⟩]

def familyTestPath : List (Fin 95) := [19, 20, 21]
def familyTestTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+69,5,none,none⟩,
   ⟨b+74,5,some ((input s),8),none⟩,
   ⟨b+79,2,none,none⟩]

def ipv6Path : List (Fin 95) := [22]
def ipv6Trace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+81,5,none,none⟩]

def openSocketPath : List (Fin 95) := [23, 24, 25, 26]
def openSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+86,3,none,none⟩,
   ⟨b+89,4,none,some ((frame s),8)⟩,
   ⟨b+93,3,none,none⟩,
   ⟨b+96,5,none,some ((link s),8)⟩]

def openedPath : List (Fin 95) := [27, 28, 29]
def openedTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+101,4,some ((frame s),8),none⟩,
   ⟨b+105,3,none,none⟩,
   ⟨b+108,6,none,none⟩]

def keepSocketPath : List (Fin 95) := [30]
def keepSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+114,3,none,none⟩]

def listenOptPath : List (Fin 95) := [31, 32, 33, 34, 35, 36, 37]
def listenOptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+117,12,none,some ((frame s+200),8)⟩,
   ⟨b+129,3,none,none⟩,
   ⟨b+132,5,none,none⟩,
   ⟨b+137,6,none,none⟩,
   ⟨b+143,8,none,none⟩,
   ⟨b+151,9,none,some ((frame s+32),8)⟩,
   ⟨b+160,5,none,some ((link s),8)⟩]

def v6TestPath : List (Fin 95) := [38, 39]
def v6TestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+165,4,none,none⟩,
   ⟨b+169,2,none,none⟩]

def v6Path : List (Fin 95) := [40, 41, 42, 43, 44, 45, 46]
def v6Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+171,12,none,some ((frame s+200),8)⟩,
   ⟨b+183,3,none,none⟩,
   ⟨b+186,5,none,none⟩,
   ⟨b+191,6,none,none⟩,
   ⟨b+197,8,none,none⟩,
   ⟨b+205,9,none,some ((frame s+32),8)⟩,
   ⟨b+214,5,none,some ((link s),8)⟩]

def sockaddrPath : List (Fin 95) := [47, 48, 49, 50]
def sockaddrTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+219,3,none,none⟩,
   ⟨b+222,5,none,none⟩,
   ⟨b+227,8,none,none⟩,
   ⟨b+235,5,none,some ((link s),8)⟩]

def bindSocketPath : List (Fin 95) := [51, 52, 53, 54]
def bindSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+240,3,none,none⟩,
   ⟨b+243,5,none,none⟩,
   ⟨b+248,8,some ((frame s+176),8),none⟩,
   ⟨b+256,5,none,some ((link s),8)⟩]

def bindSocketTestPath : List (Fin 95) := [55, 56]
def bindSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+261,2,none,none⟩,
   ⟨b+263,2,none,none⟩]

def listenSocketPath : List (Fin 95) := [57, 58, 59]
def listenSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+265,3,none,none⟩,
   ⟨b+268,5,none,none⟩,
   ⟨b+273,5,none,some ((link s),8)⟩]

def listenSocketTestPath : List (Fin 95) := [60, 61]
def listenSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+278,2,none,none⟩,
   ⟨b+280,2,none,none⟩]

def localNamePath : List (Fin 95) := [62, 63, 64, 65, 66]
def localNameTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+282,12,none,some ((frame s+176),8)⟩,
   ⟨b+294,3,none,none⟩,
   ⟨b+297,5,none,none⟩,
   ⟨b+302,8,none,none⟩,
   ⟨b+310,5,none,some ((link s),8)⟩]

def localNameTestPath : List (Fin 95) := [67, 68]
def localNameTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+315,2,none,none⟩,
   ⟨b+317,2,none,none⟩]

def addressPath : List (Fin 95) := [69, 70, 71, 72]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+319,5,none,none⟩,
   ⟨b+324,8,none,none⟩,
   ⟨b+332,5,none,none⟩,
   ⟨b+337,5,none,some ((link s),8)⟩]

def installPath : List (Fin 95) := [73, 74, 75, 76, 77]
def installTrace (b : Word) (s : Cpu) (slot : Word) : List Observation :=
  [⟨b+342,4,some ((context s+32),8),none⟩,
   ⟨b+346,5,none,some ((slot),8)⟩,
   ⟨b+351,4,none,none⟩,
   ⟨b+355,4,none,some ((context s+32),8)⟩,
   ⟨b+359,2,none,none⟩]

def openFailedPath : List (Fin 95) := [78, 79, 80]
def openFailedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+361,3,none,none⟩,
   ⟨b+364,3,none,none⟩,
   ⟨b+367,2,none,none⟩]

def lastErrorPath : List (Fin 95) := [81]
def lastErrorTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+369,5,none,some ((link s),8)⟩]

def closeSocketPath : List (Fin 95) := [82, 83, 84]
def closeSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+374,3,none,none⟩,
   ⟨b+377,3,none,none⟩,
   ⟨b+380,5,none,some ((link s),8)⟩]

def failurePath : List (Fin 95) := [85]
def failureTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+385,4,none,some ((result s),8)⟩]

def okPath : List (Fin 95) := [86]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+389,2,none,none⟩]

def leavePath : List (Fin 95) := [87, 88, 89, 90, 91, 92, 93, 94]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+391,7,none,none⟩,
   ⟨b+398,2,some ((frame s+248),8),none⟩,
   ⟨b+400,2,some ((frame s+256),8),none⟩,
   ⟨b+402,2,some ((frame s+264),8),none⟩,
   ⟨b+404,2,some ((frame s+272),8),none⟩,
   ⟨b+406,1,some ((frame s+280),8),none⟩,
   ⟨b+407,1,some ((frame s+288),8),none⟩,
   ⟨b+408,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellListen.X86_64.Windows
