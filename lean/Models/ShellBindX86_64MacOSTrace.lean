import Models.ShellBindX86_64MacOSBoundary
namespace Libp2p.ShellBind.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 103) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def resultPtrPath : List (Fin 103) := [9]
def resultPtrTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+23,3,none,none⟩]

def clearPath : List (Fin 103) := [10, 11, 12, 13, 14, 15, 16]
def clearTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,2,none,none⟩,
   ⟨b+28,4,none,some ((result s),8)⟩,
   ⟨b+32,5,none,some ((result s+8),8)⟩,
   ⟨b+37,5,none,some ((result s+16),8)⟩,
   ⟨b+42,5,none,some ((result s+24),8)⟩,
   ⟨b+47,5,none,some ((result s+32),8)⟩,
   ⟨b+52,5,none,some ((result s+40),8)⟩]

def capacityPath : List (Fin 103) := [17, 18, 19]
def capacityTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+57,6,none,none⟩,
   ⟨b+63,5,some ((context s+96),8),none⟩,
   ⟨b+68,6,none,none⟩]

def familyTestPath : List (Fin 103) := [20, 21, 22]
def familyTestTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+74,5,none,none⟩,
   ⟨b+79,5,some ((input s),8),none⟩,
   ⟨b+84,2,none,none⟩]

def ipv6Path : List (Fin 103) := [23]
def ipv6Trace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+86,5,none,none⟩]

def openSocketPath : List (Fin 103) := [24, 25, 26, 27, 28, 29, 30, 31]
def openSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+91,3,none,none⟩,
   ⟨b+94,5,none,some ((frame s+48),8)⟩,
   ⟨b+99,9,none,some ((frame s+56),8)⟩,
   ⟨b+108,9,none,some ((frame s+64),8)⟩,
   ⟨b+117,9,none,some ((frame s+72),8)⟩,
   ⟨b+126,9,none,some ((frame s+80),8)⟩,
   ⟨b+135,5,none,none⟩,
   ⟨b+140,5,none,some ((link s),8)⟩]

def openedPath : List (Fin 103) := [32, 33, 34]
def openedTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+145,5,some ((frame s+48),8),none⟩,
   ⟨b+150,3,none,none⟩,
   ⟨b+153,6,none,none⟩]

def keepSocketPath : List (Fin 103) := [35]
def keepSocketTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+159,3,none,none⟩]

def v6TestPath : List (Fin 103) := [36, 37]
def v6TestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+162,4,none,none⟩,
   ⟨b+166,2,none,none⟩]

def v6Path : List (Fin 103) := [38, 39, 40, 41, 42, 43, 44]
def v6Trace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+168,12,none,some ((frame s+200),8)⟩,
   ⟨b+180,3,none,none⟩,
   ⟨b+183,5,none,none⟩,
   ⟨b+188,5,none,none⟩,
   ⟨b+193,8,none,none⟩,
   ⟨b+201,6,none,none⟩,
   ⟨b+207,5,none,some ((link s),8)⟩]

def recvBufPath : List (Fin 103) := [45, 46, 47, 48, 49, 50, 51]
def recvBufTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+212,12,none,some ((frame s+200),8)⟩,
   ⟨b+224,3,none,none⟩,
   ⟨b+227,5,none,none⟩,
   ⟨b+232,5,none,none⟩,
   ⟨b+237,8,none,none⟩,
   ⟨b+245,6,none,none⟩,
   ⟨b+251,5,none,some ((link s),8)⟩]

def sendBufPath : List (Fin 103) := [52, 53, 54, 55, 56, 57, 58]
def sendBufTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+256,12,none,some ((frame s+200),8)⟩,
   ⟨b+268,3,none,none⟩,
   ⟨b+271,5,none,none⟩,
   ⟨b+276,5,none,none⟩,
   ⟨b+281,8,none,none⟩,
   ⟨b+289,6,none,none⟩,
   ⟨b+295,5,none,some ((link s),8)⟩]

def sockaddrPath : List (Fin 103) := [59, 60, 61, 62]
def sockaddrTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+300,3,none,none⟩,
   ⟨b+303,5,none,none⟩,
   ⟨b+308,8,none,none⟩,
   ⟨b+316,5,none,some ((link s),8)⟩]

def bindSocketPath : List (Fin 103) := [63, 64, 65, 66]
def bindSocketTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+321,3,none,none⟩,
   ⟨b+324,5,none,none⟩,
   ⟨b+329,8,some ((frame s+176),8),none⟩,
   ⟨b+337,5,none,some ((link s),8)⟩]

def bindSocketTestPath : List (Fin 103) := [67, 68]
def bindSocketTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+342,2,none,none⟩,
   ⟨b+344,2,none,none⟩]

def localNamePath : List (Fin 103) := [69, 70, 71, 72, 73]
def localNameTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+346,12,none,some ((frame s+176),8)⟩,
   ⟨b+358,3,none,none⟩,
   ⟨b+361,5,none,none⟩,
   ⟨b+366,8,none,none⟩,
   ⟨b+374,5,none,some ((link s),8)⟩]

def localNameTestPath : List (Fin 103) := [74, 75]
def localNameTestTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+379,2,none,none⟩,
   ⟨b+381,2,none,none⟩]

def addressPath : List (Fin 103) := [76, 77, 78, 79]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+383,5,none,none⟩,
   ⟨b+388,8,none,none⟩,
   ⟨b+396,5,none,none⟩,
   ⟨b+401,5,none,some ((link s),8)⟩]

def installPath : List (Fin 103) := [80, 81, 82, 83, 84, 85]
def installTrace (b : Word) (s : Cpu) (slot : Word) : List Observation :=
  [⟨b+406,4,some ((context s+96),8),none⟩,
   ⟨b+410,5,none,some ((result s+8),8)⟩,
   ⟨b+415,5,none,some ((slot),8)⟩,
   ⟨b+420,4,none,none⟩,
   ⟨b+424,4,none,some ((context s+96),8)⟩,
   ⟨b+428,2,none,none⟩]

def openFailedPath : List (Fin 103) := [86, 87, 88]
def openFailedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+430,3,none,none⟩,
   ⟨b+433,3,none,none⟩,
   ⟨b+436,2,none,none⟩]

def lastErrorPath : List (Fin 103) := [89]
def lastErrorTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+438,5,none,some ((link s),8)⟩]

def closeSocketPath : List (Fin 103) := [90, 91, 92]
def closeSocketTrace (b : Word) (s : Cpu) (tls : Word) : List Observation :=
  [⟨b+443,3,some ((tls),4),none⟩,
   ⟨b+446,3,none,none⟩,
   ⟨b+449,5,none,some ((link s),8)⟩]

def failurePath : List (Fin 103) := [93]
def failureTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+454,4,none,some ((result s),8)⟩]

def okPath : List (Fin 103) := [94]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+458,2,none,none⟩]

def leavePath : List (Fin 103) := [95, 96, 97, 98, 99, 100, 101, 102]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+460,7,none,none⟩,
   ⟨b+467,2,some ((frame s+248),8),none⟩,
   ⟨b+469,2,some ((frame s+256),8),none⟩,
   ⟨b+471,2,some ((frame s+264),8),none⟩,
   ⟨b+473,2,some ((frame s+272),8),none⟩,
   ⟨b+475,1,some ((frame s+280),8),none⟩,
   ⟨b+476,1,some ((frame s+288),8),none⟩,
   ⟨b+477,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellBind.X86_64.MacOS
