import Models.ShellListenX86_64LinuxBoundary
namespace Libp2p.ShellListen.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 94) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def resultPtrPath : List (Fin 94) := [9]
def resultPtrTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+23,3,none,none⟩]

def clearPath : List (Fin 94) := [10, 11, 12, 13, 14, 15]
def clearTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,2,none,none⟩,
   ⟨b+28,4,none,some ((result s),8)⟩,
   ⟨b+32,5,none,some ((result s+8),8)⟩,
   ⟨b+37,5,none,some ((result s+16),8)⟩,
   ⟨b+42,5,none,some ((result s+24),8)⟩,
   ⟨b+47,5,none,some ((result s+32),8)⟩]

def capacityPath : List (Fin 94) := [16, 17, 18]
def capacityTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+52,6,none,none⟩,
   ⟨b+58,5,some ((context s+32),8),none⟩,
   ⟨b+63,6,none,none⟩]

def familyTestPath : List (Fin 94) := [19, 20, 21]
def familyTestTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+69,5,none,none⟩,
   ⟨b+74,5,some ((input s),8),none⟩,
   ⟨b+79,2,none,none⟩]

def ipv6Path : List (Fin 94) := [22]
def ipv6Trace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+81,5,none,none⟩]

def openSocketPath : List (Fin 94) := [23, 24, 25, 26]
def openSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+86,3,none,none⟩,
   ⟨b+89,5,none,none⟩,
   ⟨b+94,2,none,none⟩,
   ⟨b+96,5,none,none⟩]

def openedPath : List (Fin 94) := [27, 28]
def openedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+103,3,none,none⟩,
   ⟨b+106,6,none,none⟩]

def keepSocketPath : List (Fin 94) := [29]
def keepSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+112,3,none,none⟩]

def listenOptPath : List (Fin 94) := [30, 31, 32, 33, 34, 35, 36]
def listenOptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+115,12,none,some ((frame s+200),8)⟩,
   ⟨b+127,3,none,none⟩,
   ⟨b+130,5,none,none⟩,
   ⟨b+135,5,none,none⟩,
   ⟨b+140,8,none,none⟩,
   ⟨b+148,6,none,none⟩,
   ⟨b+154,5,none,none⟩]

def v6TestPath : List (Fin 94) := [37, 38]
def v6TestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+161,4,none,none⟩,
   ⟨b+165,2,none,none⟩]

def v6Path : List (Fin 94) := [39, 40, 41, 42, 43, 44, 45]
def v6Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+167,12,none,some ((frame s+200),8)⟩,
   ⟨b+179,3,none,none⟩,
   ⟨b+182,5,none,none⟩,
   ⟨b+187,5,none,none⟩,
   ⟨b+192,8,none,none⟩,
   ⟨b+200,6,none,none⟩,
   ⟨b+206,5,none,none⟩]

def sockaddrPath : List (Fin 94) := [46, 47, 48, 49]
def sockaddrTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+213,3,none,none⟩,
   ⟨b+216,5,none,none⟩,
   ⟨b+221,8,none,none⟩,
   ⟨b+229,5,none,some ((link s),8)⟩]

def bindSocketPath : List (Fin 94) := [50, 51, 52, 53]
def bindSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+234,3,none,none⟩,
   ⟨b+237,5,none,none⟩,
   ⟨b+242,8,some ((frame s+176),8),none⟩,
   ⟨b+250,5,none,none⟩]

def bindSocketTestPath : List (Fin 94) := [54, 55]
def bindSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+257,3,none,none⟩,
   ⟨b+260,2,none,none⟩]

def listenSocketPath : List (Fin 94) := [56, 57, 58]
def listenSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+262,3,none,none⟩,
   ⟨b+265,5,none,none⟩,
   ⟨b+270,5,none,none⟩]

def listenSocketTestPath : List (Fin 94) := [59, 60]
def listenSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+277,3,none,none⟩,
   ⟨b+280,2,none,none⟩]

def localNamePath : List (Fin 94) := [61, 62, 63, 64, 65]
def localNameTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+282,12,none,some ((frame s+176),8)⟩,
   ⟨b+294,3,none,none⟩,
   ⟨b+297,5,none,none⟩,
   ⟨b+302,8,none,none⟩,
   ⟨b+310,5,none,none⟩]

def localNameTestPath : List (Fin 94) := [66, 67]
def localNameTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+317,3,none,none⟩,
   ⟨b+320,2,none,none⟩]

def addressPath : List (Fin 94) := [68, 69, 70, 71]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+322,5,none,none⟩,
   ⟨b+327,8,none,none⟩,
   ⟨b+335,5,none,none⟩,
   ⟨b+340,5,none,some ((link s),8)⟩]

def installPath : List (Fin 94) := [72, 73, 74, 75, 76]
def installTrace (b : Word) (s : Cpu) (slot : Word) : List Observation :=
  [⟨b+345,4,some ((context s+32),8),none⟩,
   ⟨b+349,5,none,some ((slot),8)⟩,
   ⟨b+354,4,none,none⟩,
   ⟨b+358,4,none,some ((context s+32),8)⟩,
   ⟨b+362,2,none,none⟩]

def openFailedPath : List (Fin 94) := [77, 78, 79]
def openFailedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+364,3,none,none⟩,
   ⟨b+367,3,none,none⟩,
   ⟨b+370,2,none,none⟩]

def closeSocketPath : List (Fin 94) := [80, 81, 82, 83]
def closeSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+372,3,none,none⟩,
   ⟨b+375,3,none,none⟩,
   ⟨b+378,3,none,none⟩,
   ⟨b+381,5,none,none⟩]

def failurePath : List (Fin 94) := [84]
def failureTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+388,4,none,some ((result s),8)⟩]

def okPath : List (Fin 94) := [85]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+392,2,none,none⟩]

def leavePath : List (Fin 94) := [86, 87, 88, 89, 90, 91, 92, 93]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+394,7,none,none⟩,
   ⟨b+401,2,some ((frame s+248),8),none⟩,
   ⟨b+403,2,some ((frame s+256),8),none⟩,
   ⟨b+405,2,some ((frame s+264),8),none⟩,
   ⟨b+407,2,some ((frame s+272),8),none⟩,
   ⟨b+409,1,some ((frame s+280),8),none⟩,
   ⟨b+410,1,some ((frame s+288),8),none⟩,
   ⟨b+411,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellListen.X86_64.Linux
