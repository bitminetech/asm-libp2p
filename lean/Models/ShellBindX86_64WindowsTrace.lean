import Models.ShellBindX86_64WindowsBoundary
namespace Libp2p.ShellBind.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 99) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def resultPtrPath : List (Fin 99) := [9]
def resultPtrTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+23,3,none,none⟩]

def clearPath : List (Fin 99) := [10, 11, 12, 13, 14, 15, 16]
def clearTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,2,none,none⟩,
   ⟨b+28,4,none,some ((result s),8)⟩,
   ⟨b+32,5,none,some ((result s+8),8)⟩,
   ⟨b+37,5,none,some ((result s+16),8)⟩,
   ⟨b+42,5,none,some ((result s+24),8)⟩,
   ⟨b+47,5,none,some ((result s+32),8)⟩,
   ⟨b+52,5,none,some ((result s+40),8)⟩]

def capacityPath : List (Fin 99) := [17, 18, 19]
def capacityTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+57,6,none,none⟩,
   ⟨b+63,5,some ((context s+96),8),none⟩,
   ⟨b+68,6,none,none⟩]

def familyTestPath : List (Fin 99) := [20, 21, 22]
def familyTestTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+74,5,none,none⟩,
   ⟨b+79,5,some ((input s),8),none⟩,
   ⟨b+84,2,none,none⟩]

def ipv6Path : List (Fin 99) := [23]
def ipv6Trace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+86,5,none,none⟩]

def openSocketPath : List (Fin 99) := [24, 25, 26, 27]
def openSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+91,3,none,none⟩,
   ⟨b+94,4,none,some ((frame s),8)⟩,
   ⟨b+98,3,none,none⟩,
   ⟨b+101,5,none,some ((link s),8)⟩]

def openedPath : List (Fin 99) := [28, 29, 30]
def openedTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+106,4,some ((frame s),8),none⟩,
   ⟨b+110,3,none,none⟩,
   ⟨b+113,6,none,none⟩]

def keepSocketPath : List (Fin 99) := [31]
def keepSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+119,3,none,none⟩]

def v6TestPath : List (Fin 99) := [32, 33]
def v6TestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+122,4,none,none⟩,
   ⟨b+126,2,none,none⟩]

def v6Path : List (Fin 99) := [34, 35, 36, 37, 38, 39, 40]
def v6Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+128,12,none,some ((frame s+200),8)⟩,
   ⟨b+140,3,none,none⟩,
   ⟨b+143,5,none,none⟩,
   ⟨b+148,6,none,none⟩,
   ⟨b+154,8,none,none⟩,
   ⟨b+162,9,none,some ((frame s+32),8)⟩,
   ⟨b+171,5,none,some ((link s),8)⟩]

def recvBufPath : List (Fin 99) := [41, 42, 43, 44, 45, 46, 47]
def recvBufTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+176,12,none,some ((frame s+200),8)⟩,
   ⟨b+188,3,none,none⟩,
   ⟨b+191,5,none,none⟩,
   ⟨b+196,6,none,none⟩,
   ⟨b+202,8,none,none⟩,
   ⟨b+210,9,none,some ((frame s+32),8)⟩,
   ⟨b+219,5,none,some ((link s),8)⟩]

def sendBufPath : List (Fin 99) := [48, 49, 50, 51, 52, 53, 54]
def sendBufTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+224,12,none,some ((frame s+200),8)⟩,
   ⟨b+236,3,none,none⟩,
   ⟨b+239,5,none,none⟩,
   ⟨b+244,6,none,none⟩,
   ⟨b+250,8,none,none⟩,
   ⟨b+258,9,none,some ((frame s+32),8)⟩,
   ⟨b+267,5,none,some ((link s),8)⟩]

def sockaddrPath : List (Fin 99) := [55, 56, 57, 58]
def sockaddrTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+272,3,none,none⟩,
   ⟨b+275,5,none,none⟩,
   ⟨b+280,8,none,none⟩,
   ⟨b+288,5,none,some ((link s),8)⟩]

def bindSocketPath : List (Fin 99) := [59, 60, 61, 62]
def bindSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+293,3,none,none⟩,
   ⟨b+296,5,none,none⟩,
   ⟨b+301,8,some ((frame s+176),8),none⟩,
   ⟨b+309,5,none,some ((link s),8)⟩]

def bindSocketTestPath : List (Fin 99) := [63, 64]
def bindSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+314,2,none,none⟩,
   ⟨b+316,2,none,none⟩]

def localNamePath : List (Fin 99) := [65, 66, 67, 68, 69]
def localNameTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+318,12,none,some ((frame s+176),8)⟩,
   ⟨b+330,3,none,none⟩,
   ⟨b+333,5,none,none⟩,
   ⟨b+338,8,none,none⟩,
   ⟨b+346,5,none,some ((link s),8)⟩]

def localNameTestPath : List (Fin 99) := [70, 71]
def localNameTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+351,2,none,none⟩,
   ⟨b+353,2,none,none⟩]

def addressPath : List (Fin 99) := [72, 73, 74, 75]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+355,5,none,none⟩,
   ⟨b+360,8,none,none⟩,
   ⟨b+368,5,none,none⟩,
   ⟨b+373,5,none,some ((link s),8)⟩]

def installPath : List (Fin 99) := [76, 77, 78, 79, 80, 81]
def installTrace (b : Word) (s : Cpu) (slot : Word) : List Observation :=
  [⟨b+378,4,some ((context s+96),8),none⟩,
   ⟨b+382,5,none,some ((result s+8),8)⟩,
   ⟨b+387,5,none,some ((slot),8)⟩,
   ⟨b+392,4,none,none⟩,
   ⟨b+396,4,none,some ((context s+96),8)⟩,
   ⟨b+400,2,none,none⟩]

def openFailedPath : List (Fin 99) := [82, 83, 84]
def openFailedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+402,3,none,none⟩,
   ⟨b+405,3,none,none⟩,
   ⟨b+408,2,none,none⟩]

def lastErrorPath : List (Fin 99) := [85]
def lastErrorTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+410,5,none,some ((link s),8)⟩]

def closeSocketPath : List (Fin 99) := [86, 87, 88]
def closeSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+415,3,none,none⟩,
   ⟨b+418,3,none,none⟩,
   ⟨b+421,5,none,some ((link s),8)⟩]

def failurePath : List (Fin 99) := [89]
def failureTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+426,4,none,some ((result s),8)⟩]

def okPath : List (Fin 99) := [90]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+430,2,none,none⟩]

def leavePath : List (Fin 99) := [91, 92, 93, 94, 95, 96, 97, 98]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+432,7,none,none⟩,
   ⟨b+439,2,some ((frame s+248),8),none⟩,
   ⟨b+441,2,some ((frame s+256),8),none⟩,
   ⟨b+443,2,some ((frame s+264),8),none⟩,
   ⟨b+445,2,some ((frame s+272),8),none⟩,
   ⟨b+447,1,some ((frame s+280),8),none⟩,
   ⟨b+448,1,some ((frame s+288),8),none⟩,
   ⟨b+449,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellBind.X86_64.Windows
