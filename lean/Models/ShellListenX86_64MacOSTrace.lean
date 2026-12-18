import Models.ShellListenX86_64MacOSBoundary
namespace Libp2p.ShellListen.X86_64.MacOS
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

def clearPath : List (Fin 99) := [10, 11, 12, 13, 14, 15]
def clearTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,2,none,none⟩,
   ⟨b+28,4,none,some ((result s),8)⟩,
   ⟨b+32,5,none,some ((result s+8),8)⟩,
   ⟨b+37,5,none,some ((result s+16),8)⟩,
   ⟨b+42,5,none,some ((result s+24),8)⟩,
   ⟨b+47,5,none,some ((result s+32),8)⟩]

def capacityPath : List (Fin 99) := [16, 17, 18]
def capacityTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+52,6,none,none⟩,
   ⟨b+58,5,some ((context s+32),8),none⟩,
   ⟨b+63,6,none,none⟩]

def familyTestPath : List (Fin 99) := [19, 20, 21]
def familyTestTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+69,5,none,none⟩,
   ⟨b+74,5,some ((input s),8),none⟩,
   ⟨b+79,2,none,none⟩]

def ipv6Path : List (Fin 99) := [22]
def ipv6Trace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+81,5,none,none⟩]

def openSocketPath : List (Fin 99) := [23, 24, 25, 26, 27, 28, 29, 30]
def openSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+86,3,none,none⟩,
   ⟨b+89,5,none,some ((frame s+48),8)⟩,
   ⟨b+94,9,none,some ((frame s+56),8)⟩,
   ⟨b+103,9,none,some ((frame s+64),8)⟩,
   ⟨b+112,9,none,some ((frame s+72),8)⟩,
   ⟨b+121,9,none,some ((frame s+80),8)⟩,
   ⟨b+130,5,none,none⟩,
   ⟨b+135,5,none,some ((link s),8)⟩]

def openedPath : List (Fin 99) := [31, 32, 33]
def openedTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+140,5,some ((frame s+48),8),none⟩,
   ⟨b+145,3,none,none⟩,
   ⟨b+148,6,none,none⟩]

def keepSocketPath : List (Fin 99) := [34]
def keepSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+154,3,none,none⟩]

def listenOptPath : List (Fin 99) := [35, 36, 37, 38, 39, 40, 41]
def listenOptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+157,12,none,some ((frame s+200),8)⟩,
   ⟨b+169,3,none,none⟩,
   ⟨b+172,5,none,none⟩,
   ⟨b+177,5,none,none⟩,
   ⟨b+182,8,none,none⟩,
   ⟨b+190,6,none,none⟩,
   ⟨b+196,5,none,some ((link s),8)⟩]

def v6TestPath : List (Fin 99) := [42, 43]
def v6TestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+201,4,none,none⟩,
   ⟨b+205,2,none,none⟩]

def v6Path : List (Fin 99) := [44, 45, 46, 47, 48, 49, 50]
def v6Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+207,12,none,some ((frame s+200),8)⟩,
   ⟨b+219,3,none,none⟩,
   ⟨b+222,5,none,none⟩,
   ⟨b+227,5,none,none⟩,
   ⟨b+232,8,none,none⟩,
   ⟨b+240,6,none,none⟩,
   ⟨b+246,5,none,some ((link s),8)⟩]

def sockaddrPath : List (Fin 99) := [51, 52, 53, 54]
def sockaddrTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+251,3,none,none⟩,
   ⟨b+254,5,none,none⟩,
   ⟨b+259,8,none,none⟩,
   ⟨b+267,5,none,some ((link s),8)⟩]

def bindSocketPath : List (Fin 99) := [55, 56, 57, 58]
def bindSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+272,3,none,none⟩,
   ⟨b+275,5,none,none⟩,
   ⟨b+280,8,some ((frame s+176),8),none⟩,
   ⟨b+288,5,none,some ((link s),8)⟩]

def bindSocketTestPath : List (Fin 99) := [59, 60]
def bindSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+293,2,none,none⟩,
   ⟨b+295,2,none,none⟩]

def listenSocketPath : List (Fin 99) := [61, 62, 63]
def listenSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+297,3,none,none⟩,
   ⟨b+300,5,none,none⟩,
   ⟨b+305,5,none,some ((link s),8)⟩]

def listenSocketTestPath : List (Fin 99) := [64, 65]
def listenSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+310,2,none,none⟩,
   ⟨b+312,2,none,none⟩]

def localNamePath : List (Fin 99) := [66, 67, 68, 69, 70]
def localNameTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+314,12,none,some ((frame s+176),8)⟩,
   ⟨b+326,3,none,none⟩,
   ⟨b+329,5,none,none⟩,
   ⟨b+334,8,none,none⟩,
   ⟨b+342,5,none,some ((link s),8)⟩]

def localNameTestPath : List (Fin 99) := [71, 72]
def localNameTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+347,2,none,none⟩,
   ⟨b+349,2,none,none⟩]

def addressPath : List (Fin 99) := [73, 74, 75, 76]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+351,5,none,none⟩,
   ⟨b+356,8,none,none⟩,
   ⟨b+364,5,none,none⟩,
   ⟨b+369,5,none,some ((link s),8)⟩]

def installPath : List (Fin 99) := [77, 78, 79, 80, 81]
def installTrace (b : Word) (s : Cpu) (slot : Word) : List Observation :=
  [⟨b+374,4,some ((context s+32),8),none⟩,
   ⟨b+378,5,none,some ((slot),8)⟩,
   ⟨b+383,4,none,none⟩,
   ⟨b+387,4,none,some ((context s+32),8)⟩,
   ⟨b+391,2,none,none⟩]

def openFailedPath : List (Fin 99) := [82, 83, 84]
def openFailedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+393,3,none,none⟩,
   ⟨b+396,3,none,none⟩,
   ⟨b+399,2,none,none⟩]

def lastErrorPath : List (Fin 99) := [85]
def lastErrorTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+401,5,none,some ((link s),8)⟩]

def closeSocketPath : List (Fin 99) := [86, 87, 88]
def closeSocketTrace (b : Word) (s : Cpu) (tls : Word) : List Observation :=
  [⟨b+406,3,some ((tls),4),none⟩,
   ⟨b+409,3,none,none⟩,
   ⟨b+412,5,none,some ((link s),8)⟩]

def failurePath : List (Fin 99) := [89]
def failureTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+417,4,none,some ((result s),8)⟩]

def okPath : List (Fin 99) := [90]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+421,2,none,none⟩]

def leavePath : List (Fin 99) := [91, 92, 93, 94, 95, 96, 97, 98]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+423,7,none,none⟩,
   ⟨b+430,2,some ((frame s+248),8),none⟩,
   ⟨b+432,2,some ((frame s+256),8),none⟩,
   ⟨b+434,2,some ((frame s+264),8),none⟩,
   ⟨b+436,2,some ((frame s+272),8),none⟩,
   ⟨b+438,1,some ((frame s+280),8),none⟩,
   ⟨b+439,1,some ((frame s+288),8),none⟩,
   ⟨b+440,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellListen.X86_64.MacOS
