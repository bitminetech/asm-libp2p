import Models.ShellFlushX86_64MacOSBoundary
namespace Libp2p.ShellFlush.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 84) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
def saveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,1,none,some ((frame s+144),8)⟩,
   ⟨b+1,1,none,some ((frame s+136),8)⟩,
   ⟨b+2,2,none,some ((frame s+128),8)⟩,
   ⟨b+4,2,none,some ((frame s+120),8)⟩,
   ⟨b+6,2,none,some ((frame s+112),8)⟩,
   ⟨b+8,2,none,some ((frame s+104),8)⟩,
   ⟨b+10,4,none,none⟩,
   ⟨b+14,3,none,none⟩,
   ⟨b+17,3,none,none⟩]

def emptyPath : List (Fin 84) := [9, 10, 11]
def emptyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+20,4,some ((context s+24),8),none⟩,
   ⟨b+24,3,none,none⟩,
   ⟨b+27,6,none,none⟩]

def roomPath : List (Fin 84) := [12, 13, 14, 15, 16, 17]
def roomTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+33,3,some ((events s),8),none⟩,
   ⟨b+36,4,some ((events s+8),8),none⟩,
   ⟨b+40,4,some ((events s+16),8),none⟩,
   ⟨b+44,5,none,none⟩,
   ⟨b+49,4,none,none⟩,
   ⟨b+53,6,none,none⟩]

def readyPath : List (Fin 84) := [18, 19]
def readyTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+59,3,none,none⟩,
   ⟨b+62,3,none,none⟩]

def sendPath : List (Fin 84) := [20, 21, 22, 23, 24, 25]
def sendTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+65,3,some ((context s),8),none⟩,
   ⟨b+68,5,none,none⟩,
   ⟨b+73,3,none,none⟩,
   ⟨b+76,3,none,none⟩,
   ⟨b+79,5,none,none⟩,
   ⟨b+84,5,none,some ((link s),8)⟩]

def replyPath : List (Fin 84) := [31, 32]
def replyTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+105,4,none,none⟩,
   ⟨b+109,2,none,none⟩]

def zeroPath : List (Fin 84) := [33, 34]
def zeroTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+111,3,none,none⟩,
   ⟨b+114,2,none,none⟩]

def testPath : List (Fin 84) := [35]
def testTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+116,2,none,none⟩]

def creditPath : List (Fin 84) := [36, 37, 38]
def creditTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+118,3,none,none⟩,
   ⟨b+121,3,none,none⟩,
   ⟨b+124,2,none,none⟩]

def compactPath : List (Fin 84) := [39, 40]
def compactTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+126,3,none,none⟩,
   ⟨b+129,6,none,none⟩]

def movePath : List (Fin 84) := [41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]
def moveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+135,5,none,none⟩,
   ⟨b+140,7,none,some ((frame s+48),8)⟩,
   ⟨b+147,8,none,some ((frame s+56),8)⟩,
   ⟨b+155,4,none,some ((frame s+64),8)⟩,
   ⟨b+159,4,none,some ((frame s+72),8)⟩,
   ⟨b+163,8,none,some ((frame s+80),8)⟩,
   ⟨b+171,3,none,none⟩,
   ⟨b+174,4,none,some ((frame s+88),8)⟩,
   ⟨b+178,3,none,none⟩,
   ⟨b+181,4,none,none⟩,
   ⟨b+185,5,none,some ((link s),8)⟩]

def countPath : List (Fin 84) := [52]
def countTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+190,4,none,some ((context s+24),8)⟩]

def notifyPath : List (Fin 84) := [53, 54, 55, 56, 57, 58, 59, 60, 61]
def notifyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+194,3,none,none⟩,
   ⟨b+197,5,none,none⟩,
   ⟨b+202,4,some ((context s+8),8),none⟩,
   ⟨b+206,3,none,none⟩,
   ⟨b+209,5,none,some ((frame s+48),8)⟩,
   ⟨b+214,5,none,some ((frame s+56),8)⟩,
   ⟨b+219,5,none,some ((frame s+64),8)⟩,
   ⟨b+224,5,none,none⟩,
   ⟨b+229,5,none,some ((link s),8)⟩]

def normalPath : List (Fin 84) := [62, 63]
def normalTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+234,3,none,none⟩,
   ⟨b+237,2,none,none⟩]

def skipPath : List (Fin 84) := [64]
def skipTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+239,2,none,none⟩]

def failedPath : List (Fin 84) := [65, 66, 67, 68]
def failedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+241,3,none,none⟩,
   ⟨b+244,3,none,none⟩,
   ⟨b+247,3,none,none⟩,
   ⟨b+250,2,none,none⟩]

def dropPath : List (Fin 84) := [69, 70, 71, 72, 73, 74]
def dropTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+252,3,none,none⟩,
   ⟨b+255,3,none,none⟩,
   ⟨b+258,3,none,none⟩,
   ⟨b+261,5,none,some ((frame s+48),8)⟩,
   ⟨b+266,5,none,none⟩,
   ⟨b+271,5,none,some ((link s),8)⟩]

def okPath : List (Fin 84) := [75]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+276,2,none,none⟩]

def leavePath : List (Fin 84) := [76, 77, 78, 79, 80, 81, 82, 83]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+278,4,none,none⟩,
   ⟨b+282,2,some ((frame s+104),8),none⟩,
   ⟨b+284,2,some ((frame s+112),8),none⟩,
   ⟨b+286,2,some ((frame s+120),8),none⟩,
   ⟨b+288,2,some ((frame s+128),8),none⟩,
   ⟨b+290,1,some ((frame s+136),8),none⟩,
   ⟨b+291,1,some ((frame s+144),8),none⟩,
   ⟨b+292,1,some ((s.regs.rsp),8),none⟩]

def checkPath : List (Fin 84) := [26, 27]
def checkTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+89,4,none,none⟩,
   ⟨b+93,2,none,none⟩]

def errnoPath : List (Fin 84) := [28]
def errnoTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+95,5,none,some ((link s),8)⟩]

def negativePath : List (Fin 84) := [29, 30]
def negativeTrace (b tls : Word) : List Observation :=
  [⟨b+100,2,some ((tls),4),none⟩,
   ⟨b+102,3,none,none⟩]

end Libp2p.ShellFlush.X86_64.MacOS
