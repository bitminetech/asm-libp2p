import Models.ShellUdpReadX86_64MacOSBoundary
namespace Libp2p.ShellUdpRead.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 53) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def indexPath : List (Fin 53) := [9, 10]
def indexTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+23,3,some ((indexPtr s),8),none⟩,
   ⟨b+26,5,some ((socketPtr s q),8),none⟩]

def roomPath : List (Fin 53) := [11, 12, 13, 14, 15]
def roomTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+31,4,some ((events s),8),none⟩,
   ⟨b+35,4,some ((events s+8),8),none⟩,
   ⟨b+39,4,some ((events s+16),8),none⟩,
   ⟨b+43,6,none,none⟩,
   ⟨b+49,6,none,none⟩]

def preparePath : List (Fin 53) := [16, 17, 18, 19]
def prepareTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+55,4,some ((events s+8),8),none⟩,
   ⟨b+59,4,some ((events s+16),8),none⟩,
   ⟨b+63,3,none,none⟩,
   ⟨b+66,12,none,some ((desc s+128),8)⟩]

def receivePath : List (Fin 53) := [20, 21, 22, 23, 24, 25, 26]
def receiveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+78,3,none,none⟩,
   ⟨b+81,4,none,none⟩,
   ⟨b+85,5,none,none⟩,
   ⟨b+90,5,none,none⟩,
   ⟨b+95,8,none,none⟩,
   ⟨b+103,5,none,none⟩,
   ⟨b+108,5,none,some ((link s),8)⟩]

def resultPath : List (Fin 53) := [27, 28]
def resultTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+113,6,none,none⟩,
   ⟨b+119,2,none,none⟩]

def addressPath : List (Fin 53) := [29, 30, 31, 32, 33]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+121,3,none,none⟩,
   ⟨b+124,5,none,none⟩,
   ⟨b+129,8,none,none⟩,
   ⟨b+137,4,none,none⟩,
   ⟨b+141,5,none,some ((link s),8)⟩]

def testPath : List (Fin 53) := [34, 35]
def testTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+146,3,none,none⟩,
   ⟨b+149,2,none,none⟩]

def recordPath : List (Fin 53) := [36, 37, 38, 39, 40, 41, 42, 43]
def recordTrace (b : Word) (s : Cpu) (p : Word) : List Observation :=
  [⟨b+151,4,none,none⟩,
   ⟨b+155,4,none,none⟩,
   ⟨b+159,3,none,some ((p),8)⟩,
   ⟨b+162,8,none,some ((p+8),8)⟩,
   ⟨b+170,4,none,some ((p+16),8)⟩,
   ⟨b+174,4,none,some ((p+56),8)⟩,
   ⟨b+178,4,some ((events s+16),8),some ((events s+16),8)⟩,
   ⟨b+182,5,none,none⟩]

def okPath : List (Fin 53) := [44]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+187,2,none,none⟩]

def leavePath : List (Fin 53) := [45, 46, 47, 48, 49, 50, 51, 52]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+189,7,none,none⟩,
   ⟨b+196,2,some ((frame s+248),8),none⟩,
   ⟨b+198,2,some ((frame s+256),8),none⟩,
   ⟨b+200,2,some ((frame s+264),8),none⟩,
   ⟨b+202,2,some ((frame s+272),8),none⟩,
   ⟨b+204,1,some ((frame s+280),8),none⟩,
   ⟨b+205,1,some ((frame s+288),8),none⟩,
   ⟨b+206,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellUdpRead.X86_64.MacOS
