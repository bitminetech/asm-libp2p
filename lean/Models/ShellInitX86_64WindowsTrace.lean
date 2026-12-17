import Models.ShellInitX86_64WindowsBoundary
namespace Libp2p.ShellInit.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

def Single (r : Rights) (b : Word) (x : Cpu) (trace : List Observation) (u : Cpu) :=
  Segment r b x trace u ∧ ∀ w, Segment r b x trace w → w = u

def enterPath : List (Fin 43) := [0, 1, 2, 3]
def enterTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+0,4,none,none⟩,
   ⟨b+4,5,none,some ((frame s+48),8)⟩,
   ⟨b+9,3,none,none⟩,
   ⟨b+12,5,none,some ((link s),8)⟩]

def rejectPath : List (Fin 43) := [4, 5]
def rejectTrace (b : Word) (_s : Cpu) : List Observation :=
  [⟨b+17,3,none,none⟩,
   ⟨b+20,6,none,none⟩]

def smallPath : List (Fin 43) := [4, 5, 6, 7, 8, 9, 10]
def smallTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+17,3,none,none⟩,
   ⟨b+20,6,none,none⟩,
   ⟨b+26,5,none,none⟩,
   ⟨b+31,5,some ((frame s+48),8),none⟩,
   ⟨b+36,3,some ((context s),8),none⟩,
   ⟨b+39,4,some ((layout s),8),none⟩,
   ⟨b+43,2,none,none⟩]

def beginFillPath : List (Fin 43) := [4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
def beginFillTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+17,3,none,none⟩,
   ⟨b+20,6,none,none⟩,
   ⟨b+26,5,none,none⟩,
   ⟨b+31,5,some ((frame s+48),8),none⟩,
   ⟨b+36,3,some ((context s),8),none⟩,
   ⟨b+39,4,some ((layout s),8),none⟩,
   ⟨b+43,2,none,none⟩,
   ⟨b+45,7,none,none⟩,
   ⟨b+52,4,none,none⟩,
   ⟨b+56,5,none,none⟩]

def slotPath : List (Fin 43) := [14, 15, 16, 17]
def slotTrace (b p : Word) : List Observation :=
  [⟨b+61,3,none,some ((p),8)⟩,
   ⟨b+64,4,none,none⟩,
   ⟨b+68,4,none,none⟩,
   ⟨b+72,2,none,none⟩]

def fixedPath : List (Fin 43) := [18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]
def fixedTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+74,5,some ((layout s+8),8),none⟩,
   ⟨b+79,5,some ((layout s+16),8),none⟩,
   ⟨b+84,5,some ((layout s+24),8),none⟩,
   ⟨b+89,5,some ((layout s+32),8),none⟩,
   ⟨b+94,5,some ((layout s+40),8),none⟩,
   ⟨b+99,2,none,none⟩,
   ⟨b+101,4,none,some ((context s+8),8)⟩,
   ⟨b+105,4,none,some ((context s+16),8)⟩,
   ⟨b+109,4,none,some ((context s+24),8)⟩,
   ⟨b+113,4,none,some ((context s+32),8)⟩,
   ⟨b+117,4,none,some ((context s+80),8)⟩,
   ⟨b+121,4,none,some ((context s+88),8)⟩,
   ⟨b+125,4,none,some ((context s+96),8)⟩,
   ⟨b+129,3,none,none⟩]

def recordPath : List (Fin 43) := [32, 33, 34, 35, 36, 37]
def recordTrace (b p : Word) : List Observation :=
  [⟨b+132,3,none,some ((p),8)⟩,
   ⟨b+135,4,none,some ((p+16),8)⟩,
   ⟨b+139,4,none,some ((p+24),8)⟩,
   ⟨b+143,3,none,none⟩,
   ⟨b+146,4,none,none⟩,
   ⟨b+150,2,none,none⟩]

def readyPath : List (Fin 43) := [38, 39, 40]
def readyTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+152,4,none,some ((context s+72),8)⟩,
   ⟨b+156,5,some ((frame s+48),8),none⟩,
   ⟨b+161,5,none,some ((link s),8)⟩]

def leavePath : List (Fin 43) := [41, 42]
def leaveTrace (b : Word) (s : Cpu) : List Observation :=
  [⟨b+166,4,none,none⟩,
   ⟨b+170,1,some ((s.regs.rsp),8),none⟩]


def fillTrace (b : Word) (s : Cpu) : List Observation :=
  beginFillTrace b s ++ (events (slotTrace b) 8 28 (context s+40) ++
   (fixedTrace b s ++ (events (recordTrace b) (ShellLayout.stride (params s)) (params s).capacity.toNat
       (context s+ShellLayout.entriesOffset (params s)) ++ readyTrace b s)))

end Libp2p.ShellInit.X86_64.Windows
