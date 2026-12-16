import Models.GSSendPruneX86_64Contract
namespace Libp2p.GSSendPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)



def initial (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,4,none,some (slot s,8)⟩,
   ⟨b+8,5,none,some (slot s+8,8)⟩,
   ⟨b+13,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+17,3,none,none⟩,
   ⟨b+20,4,some (topicSlot s.regs.rdi q+16,8),none⟩,
   ⟨b+24,3,none,none⟩,
   ⟨b+27,4,none,none⟩]

def innerRound (b : Word) : List Observation :=
  [⟨b+31,4,none,none⟩,
   ⟨b+35,4,none,none⟩,
   ⟨b+39,3,none,none⟩,
   ⟨b+42,2,none,none⟩]

def readBackoff (b : Word) (s : Cpu) : List Observation :=
  [⟨b+44,4,some (s.regs.rsi+64,8),none⟩,
   ⟨b+48,4,none,none⟩]

def backoffRound (b : Word) : List Observation :=
  [⟨b+52,4,none,none⟩,
   ⟨b+56,4,none,none⟩,
   ⟨b+60,3,none,none⟩,
   ⟨b+63,2,none,none⟩]

def saveBody (b : Word) (s : Cpu) : List Observation :=
  [⟨b+65,4,none,some (s.regs.rsi+56,8)⟩,
   ⟨b+69,3,none,none⟩,
   ⟨b+72,4,none,none⟩]

def outerRound (b : Word) : List Observation :=
  [⟨b+76,4,none,none⟩,
   ⟨b+80,4,none,none⟩,
   ⟨b+84,3,none,none⟩,
   ⟨b+87,2,none,none⟩]

def reservePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+89,4,none,some (s.regs.rsi+16,8)⟩,
   ⟨b+93,5,none,none⟩,
   ⟨b+98,4,none,some (s.regs.rsi+24,8)⟩,
   ⟨b+102,5,none,some (frame s,8)⟩]

def checkPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+107,5,some (slot s+8,8),none⟩,
   ⟨b+112,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+116,3,none,none⟩,
   ⟨b+119,6,none,none⟩]

def prepareWrite (b : Word) (s : Cpu) (a : Word) : List Observation :=
  [⟨b+125,4,some (slot s,8),none⟩,
   ⟨b+129,3,none,none⟩,
   ⟨b+132,3,none,some (a,1)⟩,
   ⟨b+135,4,none,none⟩,
   ⟨b+139,4,some (s.regs.rsi+56,8),none⟩]

def outerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+143,7,none,none⟩,
   ⟨b+150,2,none,none⟩,
   ⟨b+152,3,none,none⟩,
   ⟨b+155,6,none,none⟩,
   ⟨b+161,2,none,some (a,1)⟩,
   ⟨b+163,4,none,none⟩,
   ⟨b+167,4,none,none⟩,
   ⟨b+171,2,none,none⟩]

def outerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+143,7,none,none⟩,
   ⟨b+150,2,none,none⟩,
   ⟨b+173,2,none,some (a,1)⟩,
   ⟨b+175,4,none,none⟩]

def innerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+197,7,none,none⟩,
   ⟨b+204,2,none,none⟩,
   ⟨b+206,3,none,none⟩,
   ⟨b+209,6,none,none⟩,
   ⟨b+215,2,none,some (a,1)⟩,
   ⟨b+217,4,none,none⟩,
   ⟨b+221,4,none,none⟩,
   ⟨b+225,2,none,none⟩]

def innerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+197,7,none,none⟩,
   ⟨b+204,2,none,none⟩,
   ⟨b+227,2,none,some (a,1)⟩,
   ⟨b+229,4,none,none⟩]

def writeKey (b : Word) (s : Cpu) (q : Request) (a : Word) : List Observation :=
  [⟨b+179,3,none,some (a,1)⟩,
   ⟨b+182,4,none,none⟩,
   ⟨b+186,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+190,3,none,none⟩,
   ⟨b+193,4,some (topicSlot s.regs.rdi q+16,8),none⟩]

def prepareCopy (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+233,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+237,3,none,none⟩,
   ⟨b+240,4,some (topicSlot s.regs.rdi q+16,8),none⟩,
   ⟨b+244,4,none,none⟩]

def copyByte (b : Word) (src : Word) (a : Word) : List Observation :=
  [⟨b+248,3,none,none⟩,
   ⟨b+251,2,none,none⟩,
   ⟨b+253,4,some (src,1),none⟩,
   ⟨b+257,3,none,some (a,1)⟩,
   ⟨b+260,4,none,none⟩,
   ⟨b+264,4,none,none⟩,
   ⟨b+268,4,none,none⟩,
   ⟨b+272,2,none,none⟩]

def copyDone (b : Word) : List Observation :=
  [⟨b+248,3,none,none⟩,
   ⟨b+251,2,none,none⟩]

def writeBackoff (b : Word) (s : Cpu) (a : Word) : List Observation :=
  [⟨b+274,3,none,some (a,1)⟩,
   ⟨b+277,4,none,none⟩,
   ⟨b+281,4,some (s.regs.rsi+64,8),none⟩]

def backoffMore (b : Word) (a : Word) : List Observation :=
  [⟨b+285,7,none,none⟩,
   ⟨b+292,2,none,none⟩,
   ⟨b+294,3,none,none⟩,
   ⟨b+297,6,none,none⟩,
   ⟨b+303,2,none,some (a,1)⟩,
   ⟨b+305,4,none,none⟩,
   ⟨b+309,4,none,none⟩,
   ⟨b+313,2,none,none⟩]

def backoffLast (b : Word) (a : Word) : List Observation :=
  [⟨b+285,7,none,none⟩,
   ⟨b+292,2,none,none⟩,
   ⟨b+315,2,none,some (a,1)⟩,
   ⟨b+317,4,none,none⟩]

def queuePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+321,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+325,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+329,5,none,some (frame s,8)⟩]

def exitPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+334,2,none,none⟩,
   ⟨b+336,4,none,none⟩,
   ⟨b+340,1,some (s.regs.rsp,8),none⟩]

open GSRpc (steps writes code)

def copies (b src a : Word) : Nat → List Observation
  | 0 => copyDone b
  | n+1 => copyByte b src a ++ copies b (src+1) (a+1) n

def before (b : Word) (s : Cpu) (q : Request) :=
  initial b s q ++ steps (innerRound b) (innerRound b) (code (count q)).length ++ readBackoff b s ++
    steps (backoffRound b) (backoffRound b) (code q.seconds).length ++ saveBody b s ++
    steps (outerRound b) (outerRound b) (code (inner q)).length ++ reservePhase b s

def origin (s : Cpu) (q : Request) := GSSendPrune.address s.regs.rdi q
def keyAt (s : Cpu) (q : Request) := origin s q + 1 + word (code (inner q)).length
def nameAt (s : Cpu) (q : Request) := keyAt s q + 1 + word (code (count q)).length
def backoffAt (s : Cpu) (q : Request) := nameAt s q + word q.name.length
def fillPhase (b : Word) (s : Cpu) (q : Request) :=
  prepareWrite b s (origin s q) ++
  writes (outerMore b) (outerLast b) (origin s q+1) (code (inner q)).length ++
  writeKey b s q (keyAt s q) ++
  writes (innerMore b) (innerLast b) (keyAt s q+1) (code (count q)).length ++
  prepareCopy b s q ++ copies b (source s.regs.rdi q) (nameAt s q) q.name.length ++
  writeBackoff b s (backoffAt s q) ++ writes (backoffMore b) (backoffLast b) (backoffAt s q+1) (code q.seconds).length ++ queuePhase b s

def rpcEvents (b : Word) (s : Cpu) (q : Request) :=
  GSRpc.X86_64.events (b+55328) (nested s) (rpc q)
def pushEvents (b : Word) (s : Cpu) (q : Request) :=
  GSPush.X86_64.events (b-1760) (nested s) q.push

def events (b : Word) (s : Cpu) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : Cpu) (resume : Word) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = frame s ∧ ret t = resume

def Dispatch (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment r b t (fillPhase b s q) x ∧
      Passed s x (b+334) ∧ GSPush.X86_64.Boundary r (b-1760) x q.push ∧
      GSPush.X86_64.events (b-1760) x q.push = pushEvents b s q ∧
      GSPush.X86_64.Run r (b-1760) x u q.push

def Body (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  ∃ x y z, Segment r b t (before b s q) x ∧
      Passed s x (b+107) ∧ GSRpc.X86_64.Boundary r (b+55328) x (rpc q) ∧
      GSRpc.X86_64.events (b+55328) x (rpc q) = rpcEvents b s q ∧
      GSRpc.X86_64.Run r (b+55328) x y (rpc q) ∧
      Segment r b y (checkPhase b s) z ∧ Dispatch r b s z u q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ y, Body r b s s y q ∧ Segment r b y (exitPhase b s) t
end Libp2p.GSSendPrune.X86_64
