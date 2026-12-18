import Models.ShellFlushX86_64WindowsBoundary
namespace Libp2p.ShellFlush.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 85) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def emptyPath : List (Fin 85) := [9, 10, 11]
def emptyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+20,4,some ((context s+24),8),none⟩,
   ⟨b+24,3,none,none⟩,
   ⟨b+27,6,none,none⟩]

def roomPath : List (Fin 85) := [12, 13, 14, 15, 16, 17]
def roomTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+33,3,some ((events s),8),none⟩,
   ⟨b+36,4,some ((events s+8),8),none⟩,
   ⟨b+40,4,some ((events s+16),8),none⟩,
   ⟨b+44,5,none,none⟩,
   ⟨b+49,4,none,none⟩,
   ⟨b+53,6,none,none⟩]

def readyPath : List (Fin 85) := [18, 19]
def readyTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+59,3,none,none⟩,
   ⟨b+62,3,none,none⟩]

def sendPath : List (Fin 85) := [20, 21, 22, 23, 24, 25]
def sendTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+65,3,some ((context s),8),none⟩,
   ⟨b+68,5,none,none⟩,
   ⟨b+73,3,none,none⟩,
   ⟨b+76,3,none,none⟩,
   ⟨b+79,3,none,none⟩,
   ⟨b+82,5,none,some ((link s),8)⟩]

def replyPath : List (Fin 85) := [32, 33]
def replyTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+106,6,none,none⟩,
   ⟨b+112,2,none,none⟩]

def zeroPath : List (Fin 85) := [34, 35]
def zeroTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+114,3,none,none⟩,
   ⟨b+117,2,none,none⟩]

def testPath : List (Fin 85) := [36]
def testTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+119,2,none,none⟩]

def creditPath : List (Fin 85) := [37, 38, 39]
def creditTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+121,3,none,none⟩,
   ⟨b+124,3,none,none⟩,
   ⟨b+127,2,none,none⟩]

def compactPath : List (Fin 85) := [40, 41]
def compactTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+129,3,none,none⟩,
   ⟨b+132,6,none,none⟩]

def movePath : List (Fin 85) := [42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52]
def moveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+138,5,none,none⟩,
   ⟨b+143,7,none,some ((frame s+48),8)⟩,
   ⟨b+150,8,none,some ((frame s+56),8)⟩,
   ⟨b+158,4,none,some ((frame s+64),8)⟩,
   ⟨b+162,4,none,some ((frame s+72),8)⟩,
   ⟨b+166,8,none,some ((frame s+80),8)⟩,
   ⟨b+174,3,none,none⟩,
   ⟨b+177,4,none,some ((frame s+88),8)⟩,
   ⟨b+181,3,none,none⟩,
   ⟨b+184,4,none,none⟩,
   ⟨b+188,5,none,some ((link s),8)⟩]

def countPath : List (Fin 85) := [53]
def countTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+193,4,none,some ((context s+24),8)⟩]

def notifyPath : List (Fin 85) := [54, 55, 56, 57, 58, 59, 60, 61, 62]
def notifyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+197,3,none,none⟩,
   ⟨b+200,5,none,none⟩,
   ⟨b+205,4,some ((context s+8),8),none⟩,
   ⟨b+209,3,none,none⟩,
   ⟨b+212,5,none,some ((frame s+48),8)⟩,
   ⟨b+217,5,none,some ((frame s+56),8)⟩,
   ⟨b+222,5,none,some ((frame s+64),8)⟩,
   ⟨b+227,5,none,none⟩,
   ⟨b+232,5,none,some ((link s),8)⟩]

def normalPath : List (Fin 85) := [63, 64]
def normalTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+237,3,none,none⟩,
   ⟨b+240,2,none,none⟩]

def skipPath : List (Fin 85) := [65]
def skipTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+242,2,none,none⟩]

def failedPath : List (Fin 85) := [66, 67, 68, 69]
def failedTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+244,3,none,none⟩,
   ⟨b+247,3,none,none⟩,
   ⟨b+250,3,none,none⟩,
   ⟨b+253,2,none,none⟩]

def dropPath : List (Fin 85) := [70, 71, 72, 73, 74, 75]
def dropTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+255,3,none,none⟩,
   ⟨b+258,3,none,none⟩,
   ⟨b+261,3,none,none⟩,
   ⟨b+264,5,none,some ((frame s+48),8)⟩,
   ⟨b+269,5,none,none⟩,
   ⟨b+274,5,none,some ((link s),8)⟩]

def okPath : List (Fin 85) := [76]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+279,2,none,none⟩]

def leavePath : List (Fin 85) := [77, 78, 79, 80, 81, 82, 83, 84]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+281,4,none,none⟩,
   ⟨b+285,2,some ((frame s+104),8),none⟩,
   ⟨b+287,2,some ((frame s+112),8),none⟩,
   ⟨b+289,2,some ((frame s+120),8),none⟩,
   ⟨b+291,2,some ((frame s+128),8),none⟩,
   ⟨b+293,1,some ((frame s+136),8),none⟩,
   ⟨b+294,1,some ((frame s+144),8),none⟩,
   ⟨b+295,1,some ((s.regs.rsp),8),none⟩]

def checkPath : List (Fin 85) := [26, 27, 28]
def checkTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+87,3,none,none⟩,
   ⟨b+90,4,none,none⟩,
   ⟨b+94,2,none,none⟩]

def errnoPath : List (Fin 85) := [29]
def errnoTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+96,5,none,some ((link s),8)⟩]

def negativePath : List (Fin 85) := [30, 31]
def negativeTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+101,2,none,none⟩,
   ⟨b+103,3,none,none⟩]

end Libp2p.ShellFlush.X86_64.Windows
