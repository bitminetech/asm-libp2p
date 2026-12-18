import Models.ShellAcceptPendingX86_64MacOSBoundary
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 71) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def indexPath : List (Fin 71) := [9]
def indexTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+23,3,some ((indexPtr s),8),none⟩]

def roomPath : List (Fin 71) := [10, 11, 12, 13, 14]
def roomTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,4,some ((events s),8),none⟩,
   ⟨b+30,4,some ((events s+8),8),none⟩,
   ⟨b+34,4,some ((events s+16),8),none⟩,
   ⟨b+38,4,none,none⟩,
   ⟨b+42,6,none,none⟩]

def initPath : List (Fin 71) := [15, 16, 17, 18, 19]
def initTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+48,4,some ((events s+8),8),none⟩,
   ⟨b+52,4,some ((events s+16),8),none⟩,
   ⟨b+56,3,none,none⟩,
   ⟨b+59,7,none,none⟩,
   ⟨b+66,6,none,none⟩]

def testPath : List (Fin 71) := [20, 21, 22]
def testTrace (b : Word) (_s : Cpu) (slot : Word) : List Observation :=
  [⟨b+72,4,some ((slot),8),none⟩,
   ⟨b+76,4,none,none⟩,
   ⟨b+80,2,none,none⟩]

def advancePath : List (Fin 71) := [23, 24, 25]
def advanceTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+82,4,none,none⟩,
   ⟨b+86,4,none,none⟩,
   ⟨b+90,2,none,none⟩]

def fullPath : List (Fin 71) := [26]
def fullTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+92,5,none,none⟩]

def acceptPath : List (Fin 71) := [27, 28, 29, 30, 31, 32, 33, 34, 35, 36]
def acceptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+97,12,none,some ((frame s+176),8)⟩,
   ⟨b+109,8,none,some ((frame s+184),8)⟩,
   ⟨b+117,12,none,some ((frame s+192),8)⟩,
   ⟨b+129,12,none,some ((frame s+200),8)⟩,
   ⟨b+141,12,none,some ((frame s+208),8)⟩,
   ⟨b+153,12,none,some ((frame s+216),8)⟩,
   ⟨b+165,8,none,none⟩,
   ⟨b+173,5,none,none⟩,
   ⟨b+178,8,none,none⟩,
   ⟨b+186,5,none,some ((link s),8)⟩]

def resultPath : List (Fin 71) := [37, 38, 39]
def resultTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+191,8,some ((frame s+184),8),none⟩,
   ⟨b+199,3,none,none⟩,
   ⟨b+202,2,none,none⟩]

def optionPath : List (Fin 71) := [40, 41, 42, 43, 44, 45, 46, 47]
def optionTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+204,3,none,none⟩,
   ⟨b+207,12,none,some ((frame s+200),8)⟩,
   ⟨b+219,3,none,none⟩,
   ⟨b+222,5,none,none⟩,
   ⟨b+227,5,none,none⟩,
   ⟨b+232,6,none,none⟩,
   ⟨b+238,8,none,none⟩,
   ⟨b+246,5,none,some ((link s),8)⟩]

def clearPath : List (Fin 71) := [48, 49, 50, 51, 52]
def clearTrace (b : Word) (_s : Cpu) (p : Word) : List Observation :=
  [⟨b+251,2,none,none⟩,
   ⟨b+253,4,none,some ((p+24),8)⟩,
   ⟨b+257,4,none,some ((p+32),8)⟩,
   ⟨b+261,4,none,some ((p+40),8)⟩,
   ⟨b+265,4,none,some ((p+48),8)⟩]

def addressPath : List (Fin 71) := [53, 54, 55, 56]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+269,5,none,none⟩,
   ⟨b+274,8,none,none⟩,
   ⟨b+282,4,none,none⟩,
   ⟨b+286,5,none,some ((link s),8)⟩]

def recordPath : List (Fin 71) := [57, 58, 59, 60, 61]
def recordTrace (b : Word) (s : Cpu) (slot p : Word) : List Observation :=
  [⟨b+291,4,none,some ((slot),8)⟩,
   ⟨b+295,7,none,some ((p),8)⟩,
   ⟨b+302,8,none,some ((p+8),8)⟩,
   ⟨b+310,4,none,some ((p+16),8)⟩,
   ⟨b+314,5,some ((events s+16),8),some ((events s+16),8)⟩]

def okPath : List (Fin 71) := [62]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+319,2,none,none⟩]

def leavePath : List (Fin 71) := [63, 64, 65, 66, 67, 68, 69, 70]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+321,7,none,none⟩,
   ⟨b+328,2,some ((frame s+248),8),none⟩,
   ⟨b+330,2,some ((frame s+256),8),none⟩,
   ⟨b+332,2,some ((frame s+264),8),none⟩,
   ⟨b+334,2,some ((frame s+272),8),none⟩,
   ⟨b+336,1,some ((frame s+280),8),none⟩,
   ⟨b+337,1,some ((frame s+288),8),none⟩,
   ⟨b+338,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellAcceptPending.X86_64.MacOS
