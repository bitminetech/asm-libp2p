import Models.ShellAcceptPendingX86_64WindowsBoundary
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 67) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def indexPath : List (Fin 67) := [9]
def indexTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+23,3,some ((indexPtr s),8),none⟩]

def roomPath : List (Fin 67) := [10, 11, 12, 13, 14]
def roomTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+26,4,some ((events s),8),none⟩,
   ⟨b+30,4,some ((events s+8),8),none⟩,
   ⟨b+34,4,some ((events s+16),8),none⟩,
   ⟨b+38,4,none,none⟩,
   ⟨b+42,6,none,none⟩]

def initPath : List (Fin 67) := [15, 16, 17, 18, 19]
def initTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+48,4,some ((events s+8),8),none⟩,
   ⟨b+52,4,some ((events s+16),8),none⟩,
   ⟨b+56,3,none,none⟩,
   ⟨b+59,7,none,none⟩,
   ⟨b+66,6,none,none⟩]

def testPath : List (Fin 67) := [20, 21, 22]
def testTrace (b : Word) (_s : Cpu) (slot : Word) : List Observation :=
  [⟨b+72,4,some ((slot),8),none⟩,
   ⟨b+76,4,none,none⟩,
   ⟨b+80,2,none,none⟩]

def advancePath : List (Fin 67) := [23, 24, 25]
def advanceTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+82,4,none,none⟩,
   ⟨b+86,4,none,none⟩,
   ⟨b+90,2,none,none⟩]

def fullPath : List (Fin 67) := [26]
def fullTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+92,5,none,none⟩]

def acceptPath : List (Fin 67) := [27, 28, 29, 30, 31, 32]
def acceptTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+97,12,none,some ((frame s+176),8)⟩,
   ⟨b+109,8,none,some ((frame s+184),8)⟩,
   ⟨b+117,8,none,none⟩,
   ⟨b+125,5,none,none⟩,
   ⟨b+130,8,none,none⟩,
   ⟨b+138,5,none,some ((link s),8)⟩]

def resultPath : List (Fin 67) := [33, 34, 35]
def resultTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+143,8,some ((frame s+184),8),none⟩,
   ⟨b+151,3,none,none⟩,
   ⟨b+154,2,none,none⟩]

def optionPath : List (Fin 67) := [36, 37, 38, 39, 40, 41, 42, 43]
def optionTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+156,3,none,none⟩,
   ⟨b+159,12,none,some ((frame s+200),8)⟩,
   ⟨b+171,3,none,none⟩,
   ⟨b+174,5,none,none⟩,
   ⟨b+179,6,none,none⟩,
   ⟨b+185,8,none,none⟩,
   ⟨b+193,9,none,some ((frame s+32),8)⟩,
   ⟨b+202,5,none,some ((link s),8)⟩]

def clearPath : List (Fin 67) := [44, 45, 46, 47, 48]
def clearTrace (b : Word) (_s : Cpu) (p : Word) : List Observation :=
  [⟨b+207,2,none,none⟩,
   ⟨b+209,4,none,some ((p+24),8)⟩,
   ⟨b+213,4,none,some ((p+32),8)⟩,
   ⟨b+217,4,none,some ((p+40),8)⟩,
   ⟨b+221,4,none,some ((p+48),8)⟩]

def addressPath : List (Fin 67) := [49, 50, 51, 52]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+225,5,none,none⟩,
   ⟨b+230,8,none,none⟩,
   ⟨b+238,4,none,none⟩,
   ⟨b+242,5,none,some ((link s),8)⟩]

def recordPath : List (Fin 67) := [53, 54, 55, 56, 57]
def recordTrace (b : Word) (s : Cpu) (slot p : Word) : List Observation :=
  [⟨b+247,4,none,some ((slot),8)⟩,
   ⟨b+251,7,none,some ((p),8)⟩,
   ⟨b+258,8,none,some ((p+8),8)⟩,
   ⟨b+266,4,none,some ((p+16),8)⟩,
   ⟨b+270,5,some ((events s+16),8),some ((events s+16),8)⟩]

def okPath : List (Fin 67) := [58]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+275,2,none,none⟩]

def leavePath : List (Fin 67) := [59, 60, 61, 62, 63, 64, 65, 66]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+277,7,none,none⟩,
   ⟨b+284,2,some ((frame s+248),8),none⟩,
   ⟨b+286,2,some ((frame s+256),8),none⟩,
   ⟨b+288,2,some ((frame s+264),8),none⟩,
   ⟨b+290,2,some ((frame s+272),8),none⟩,
   ⟨b+292,1,some ((frame s+280),8),none⟩,
   ⟨b+293,1,some ((frame s+288),8),none⟩,
   ⟨b+294,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellAcceptPending.X86_64.Windows
