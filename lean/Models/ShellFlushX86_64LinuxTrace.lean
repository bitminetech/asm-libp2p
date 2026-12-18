import Models.ShellFlushX86_64LinuxBoundary
namespace Libp2p.ShellFlush.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 81) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def emptyPath : List (Fin 81) := [9, 10, 11]
def emptyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+20,4,some ((context s+24),8),none⟩,
   ⟨b+24,3,none,none⟩,
   ⟨b+27,6,none,none⟩]

def roomPath : List (Fin 81) := [12, 13, 14, 15, 16, 17]
def roomTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+33,3,some ((events s),8),none⟩,
   ⟨b+36,4,some ((events s+8),8),none⟩,
   ⟨b+40,4,some ((events s+16),8),none⟩,
   ⟨b+44,5,none,none⟩,
   ⟨b+49,4,none,none⟩,
   ⟨b+53,6,none,none⟩]

def readyPath : List (Fin 81) := [18, 19]
def readyTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+59,3,none,none⟩,
   ⟨b+62,3,none,none⟩]

def sendPath : List (Fin 81) := [20, 21, 22, 23, 24, 25, 26, 27]
def sendTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+65,3,some ((context s),8),none⟩,
   ⟨b+68,5,none,none⟩,
   ⟨b+73,3,none,none⟩,
   ⟨b+76,3,none,none⟩,
   ⟨b+79,6,none,none⟩,
   ⟨b+85,3,none,none⟩,
   ⟨b+88,3,none,none⟩,
   ⟨b+91,5,none,none⟩]

def replyPath : List (Fin 81) := [28, 29]
def replyTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+98,4,none,none⟩,
   ⟨b+102,2,none,none⟩]

def zeroPath : List (Fin 81) := [30, 31]
def zeroTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+104,3,none,none⟩,
   ⟨b+107,2,none,none⟩]

def testPath : List (Fin 81) := [32]
def testTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+109,2,none,none⟩]

def creditPath : List (Fin 81) := [33, 34, 35]
def creditTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+111,3,none,none⟩,
   ⟨b+114,3,none,none⟩,
   ⟨b+117,2,none,none⟩]

def compactPath : List (Fin 81) := [36, 37]
def compactTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+119,3,none,none⟩,
   ⟨b+122,6,none,none⟩]

def movePath : List (Fin 81) := [38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48]
def moveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+128,5,none,none⟩,
   ⟨b+133,7,none,some ((frame s+48),8)⟩,
   ⟨b+140,8,none,some ((frame s+56),8)⟩,
   ⟨b+148,4,none,some ((frame s+64),8)⟩,
   ⟨b+152,4,none,some ((frame s+72),8)⟩,
   ⟨b+156,8,none,some ((frame s+80),8)⟩,
   ⟨b+164,3,none,none⟩,
   ⟨b+167,4,none,some ((frame s+88),8)⟩,
   ⟨b+171,3,none,none⟩,
   ⟨b+174,4,none,none⟩,
   ⟨b+178,5,none,some ((link s),8)⟩]

def countPath : List (Fin 81) := [49]
def countTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+183,4,none,some ((context s+24),8)⟩]

def notifyPath : List (Fin 81) := [50, 51, 52, 53, 54, 55, 56, 57, 58]
def notifyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+187,3,none,none⟩,
   ⟨b+190,5,none,none⟩,
   ⟨b+195,4,some ((context s+8),8),none⟩,
   ⟨b+199,3,none,none⟩,
   ⟨b+202,5,none,some ((frame s+48),8)⟩,
   ⟨b+207,5,none,some ((frame s+56),8)⟩,
   ⟨b+212,5,none,some ((frame s+64),8)⟩,
   ⟨b+217,5,none,none⟩,
   ⟨b+222,5,none,some ((link s),8)⟩]

def normalPath : List (Fin 81) := [59, 60]
def normalTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+227,3,none,none⟩,
   ⟨b+230,2,none,none⟩]

def skipPath : List (Fin 81) := [61]
def skipTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+232,2,none,none⟩]

def failedPath : List (Fin 81) := [62, 63, 64, 65]
def failedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+234,3,none,none⟩,
   ⟨b+237,3,none,none⟩,
   ⟨b+240,3,none,none⟩,
   ⟨b+243,2,none,none⟩]

def dropPath : List (Fin 81) := [66, 67, 68, 69, 70, 71]
def dropTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+245,3,none,none⟩,
   ⟨b+248,3,none,none⟩,
   ⟨b+251,3,none,none⟩,
   ⟨b+254,5,none,some ((frame s+48),8)⟩,
   ⟨b+259,5,none,none⟩,
   ⟨b+264,5,none,some ((link s),8)⟩]

def okPath : List (Fin 81) := [72]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+269,2,none,none⟩]

def leavePath : List (Fin 81) := [73, 74, 75, 76, 77, 78, 79, 80]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+271,4,none,none⟩,
   ⟨b+275,2,some ((frame s+104),8),none⟩,
   ⟨b+277,2,some ((frame s+112),8),none⟩,
   ⟨b+279,2,some ((frame s+120),8),none⟩,
   ⟨b+281,2,some ((frame s+128),8),none⟩,
   ⟨b+283,1,some ((frame s+136),8),none⟩,
   ⟨b+284,1,some ((frame s+144),8),none⟩,
   ⟨b+285,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellFlush.X86_64.Linux
