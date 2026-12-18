import Models.ShellBindX86_64LinuxBoundary
namespace Libp2p.ShellBind.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 98) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def resultPtrPath : List (Fin 98) := [9]
def resultPtrTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+23,3,none,none⟩]

def clearPath : List (Fin 98) := [10, 11, 12, 13, 14, 15, 16]
def clearTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,2,none,none⟩,
   ⟨b+28,4,none,some ((result s),8)⟩,
   ⟨b+32,5,none,some ((result s+8),8)⟩,
   ⟨b+37,5,none,some ((result s+16),8)⟩,
   ⟨b+42,5,none,some ((result s+24),8)⟩,
   ⟨b+47,5,none,some ((result s+32),8)⟩,
   ⟨b+52,5,none,some ((result s+40),8)⟩]

def capacityPath : List (Fin 98) := [17, 18, 19]
def capacityTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+57,6,none,none⟩,
   ⟨b+63,5,some ((context s+96),8),none⟩,
   ⟨b+68,6,none,none⟩]

def familyTestPath : List (Fin 98) := [20, 21, 22]
def familyTestTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+74,5,none,none⟩,
   ⟨b+79,5,some ((input s),8),none⟩,
   ⟨b+84,2,none,none⟩]

def ipv6Path : List (Fin 98) := [23]
def ipv6Trace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+86,5,none,none⟩]

def openSocketPath : List (Fin 98) := [24, 25, 26, 27]
def openSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+91,3,none,none⟩,
   ⟨b+94,5,none,none⟩,
   ⟨b+99,2,none,none⟩,
   ⟨b+101,5,none,none⟩]

def openedPath : List (Fin 98) := [28, 29]
def openedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+108,3,none,none⟩,
   ⟨b+111,6,none,none⟩]

def keepSocketPath : List (Fin 98) := [30]
def keepSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+117,3,none,none⟩]

def v6TestPath : List (Fin 98) := [31, 32]
def v6TestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+120,4,none,none⟩,
   ⟨b+124,2,none,none⟩]

def v6Path : List (Fin 98) := [33, 34, 35, 36, 37, 38, 39]
def v6Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+126,12,none,some ((frame s+200),8)⟩,
   ⟨b+138,3,none,none⟩,
   ⟨b+141,5,none,none⟩,
   ⟨b+146,5,none,none⟩,
   ⟨b+151,8,none,none⟩,
   ⟨b+159,6,none,none⟩,
   ⟨b+165,5,none,none⟩]

def recvBufPath : List (Fin 98) := [40, 41, 42, 43, 44, 45, 46]
def recvBufTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+172,12,none,some ((frame s+200),8)⟩,
   ⟨b+184,3,none,none⟩,
   ⟨b+187,5,none,none⟩,
   ⟨b+192,5,none,none⟩,
   ⟨b+197,8,none,none⟩,
   ⟨b+205,6,none,none⟩,
   ⟨b+211,5,none,none⟩]

def sendBufPath : List (Fin 98) := [47, 48, 49, 50, 51, 52, 53]
def sendBufTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+218,12,none,some ((frame s+200),8)⟩,
   ⟨b+230,3,none,none⟩,
   ⟨b+233,5,none,none⟩,
   ⟨b+238,5,none,none⟩,
   ⟨b+243,8,none,none⟩,
   ⟨b+251,6,none,none⟩,
   ⟨b+257,5,none,none⟩]

def sockaddrPath : List (Fin 98) := [54, 55, 56, 57]
def sockaddrTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+264,3,none,none⟩,
   ⟨b+267,5,none,none⟩,
   ⟨b+272,8,none,none⟩,
   ⟨b+280,5,none,some ((link s),8)⟩]

def bindSocketPath : List (Fin 98) := [58, 59, 60, 61]
def bindSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+285,3,none,none⟩,
   ⟨b+288,5,none,none⟩,
   ⟨b+293,8,some ((frame s+176),8),none⟩,
   ⟨b+301,5,none,none⟩]

def bindSocketTestPath : List (Fin 98) := [62, 63]
def bindSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+308,3,none,none⟩,
   ⟨b+311,2,none,none⟩]

def localNamePath : List (Fin 98) := [64, 65, 66, 67, 68]
def localNameTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+313,12,none,some ((frame s+176),8)⟩,
   ⟨b+325,3,none,none⟩,
   ⟨b+328,5,none,none⟩,
   ⟨b+333,8,none,none⟩,
   ⟨b+341,5,none,none⟩]

def localNameTestPath : List (Fin 98) := [69, 70]
def localNameTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+348,3,none,none⟩,
   ⟨b+351,2,none,none⟩]

def addressPath : List (Fin 98) := [71, 72, 73, 74]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+353,5,none,none⟩,
   ⟨b+358,8,none,none⟩,
   ⟨b+366,5,none,none⟩,
   ⟨b+371,5,none,some ((link s),8)⟩]

def installPath : List (Fin 98) := [75, 76, 77, 78, 79, 80]
def installTrace (b : Word) (s : Cpu) (slot : Word) : List Observation :=
  [⟨b+376,4,some ((context s+96),8),none⟩,
   ⟨b+380,5,none,some ((result s+8),8)⟩,
   ⟨b+385,5,none,some ((slot),8)⟩,
   ⟨b+390,4,none,none⟩,
   ⟨b+394,4,none,some ((context s+96),8)⟩,
   ⟨b+398,2,none,none⟩]

def openFailedPath : List (Fin 98) := [81, 82, 83]
def openFailedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+400,3,none,none⟩,
   ⟨b+403,3,none,none⟩,
   ⟨b+406,2,none,none⟩]

def closeSocketPath : List (Fin 98) := [84, 85, 86, 87]
def closeSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+408,3,none,none⟩,
   ⟨b+411,3,none,none⟩,
   ⟨b+414,3,none,none⟩,
   ⟨b+417,5,none,none⟩]

def failurePath : List (Fin 98) := [88]
def failureTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+424,4,none,some ((result s),8)⟩]

def okPath : List (Fin 98) := [89]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+428,2,none,none⟩]

def leavePath : List (Fin 98) := [90, 91, 92, 93, 94, 95, 96, 97]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+430,7,none,none⟩,
   ⟨b+437,2,some ((frame s+248),8),none⟩,
   ⟨b+439,2,some ((frame s+256),8),none⟩,
   ⟨b+441,2,some ((frame s+264),8),none⟩,
   ⟨b+443,2,some ((frame s+272),8),none⟩,
   ⟨b+445,1,some ((frame s+280),8),none⟩,
   ⟨b+446,1,some ((frame s+288),8),none⟩,
   ⟨b+447,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellBind.X86_64.Linux
