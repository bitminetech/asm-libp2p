import Models.ShellUdpReadX86_64WindowsBoundary
namespace Libp2p.ShellUdpRead.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def savePath : List (Fin 56) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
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

def indexPath : List (Fin 56) := [9, 10]
def indexTrace (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+23,3,some ((indexPtr s),8),none⟩,
   ⟨b+26,5,some ((socketPtr s q),8),none⟩]

def roomPath : List (Fin 56) := [11, 12, 13, 14, 15]
def roomTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+31,4,some ((events s),8),none⟩,
   ⟨b+35,4,some ((events s+8),8),none⟩,
   ⟨b+39,4,some ((events s+16),8),none⟩,
   ⟨b+43,6,none,none⟩,
   ⟨b+49,6,none,none⟩]

def preparePath : List (Fin 56) := [16, 17, 18, 19]
def prepareTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+55,4,some ((events s+8),8),none⟩,
   ⟨b+59,4,some ((events s+16),8),none⟩,
   ⟨b+63,3,none,none⟩,
   ⟨b+66,12,none,some ((desc s+128),8)⟩]

def receivePath : List (Fin 56) := [20, 21, 22, 23, 24, 25, 26, 27, 28]
def receiveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+78,3,none,none⟩,
   ⟨b+81,4,none,none⟩,
   ⟨b+85,6,none,none⟩,
   ⟨b+91,3,none,none⟩,
   ⟨b+94,5,none,none⟩,
   ⟨b+99,5,none,some ((frame s+32),8)⟩,
   ⟨b+104,8,none,none⟩,
   ⟨b+112,5,none,some ((frame s+40),8)⟩,
   ⟨b+117,5,none,some ((link s),8)⟩]

def resultPath : List (Fin 56) := [29, 30, 31]
def resultTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+122,3,none,none⟩,
   ⟨b+125,6,none,none⟩,
   ⟨b+131,2,none,none⟩]

def addressPath : List (Fin 56) := [32, 33, 34, 35, 36]
def addressTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+133,3,none,none⟩,
   ⟨b+136,5,none,none⟩,
   ⟨b+141,8,none,none⟩,
   ⟨b+149,4,none,none⟩,
   ⟨b+153,5,none,some ((link s),8)⟩]

def testPath : List (Fin 56) := [37, 38]
def testTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+158,3,none,none⟩,
   ⟨b+161,2,none,none⟩]

def recordPath : List (Fin 56) := [39, 40, 41, 42, 43, 44, 45, 46]
def recordTrace (b : Word) (s : Cpu) (p : Word) : List Observation :=
  [⟨b+163,4,none,none⟩,
   ⟨b+167,4,none,none⟩,
   ⟨b+171,3,none,some ((p),8)⟩,
   ⟨b+174,8,none,some ((p+8),8)⟩,
   ⟨b+182,4,none,some ((p+16),8)⟩,
   ⟨b+186,4,none,some ((p+56),8)⟩,
   ⟨b+190,4,some ((events s+16),8),some ((events s+16),8)⟩,
   ⟨b+194,5,none,none⟩]

def okPath : List (Fin 56) := [47]
def okTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+199,2,none,none⟩]

def leavePath : List (Fin 56) := [48, 49, 50, 51, 52, 53, 54, 55]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+201,7,none,none⟩,
   ⟨b+208,2,some ((frame s+248),8),none⟩,
   ⟨b+210,2,some ((frame s+256),8),none⟩,
   ⟨b+212,2,some ((frame s+264),8),none⟩,
   ⟨b+214,2,some ((frame s+272),8),none⟩,
   ⟨b+216,1,some ((frame s+280),8),none⟩,
   ⟨b+217,1,some ((frame s+288),8),none⟩,
   ⟨b+218,1,some ((s.regs.rsp),8),none⟩]

end Libp2p.ShellUdpRead.X86_64.Windows
