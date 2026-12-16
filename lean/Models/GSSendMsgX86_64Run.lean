import Models.GSSendMsgX86_64Contract
namespace Libp2p.GSSendMsg.X86_64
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

def saveBody (b : Word) (s : Cpu) : List Observation :=
  [⟨b+44,4,some (s.regs.rsi+56,8),none⟩,
   ⟨b+48,3,none,none⟩,
   ⟨b+51,4,none,none⟩]

def outerRound (b : Word) : List Observation :=
  [⟨b+55,4,none,none⟩,
   ⟨b+59,4,none,none⟩,
   ⟨b+63,3,none,none⟩,
   ⟨b+66,2,none,none⟩]

def reservePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+68,4,none,some (s.regs.rsi+16,8)⟩,
   ⟨b+72,5,none,none⟩,
   ⟨b+77,4,none,some (s.regs.rsi+24,8)⟩,
   ⟨b+81,5,none,some (frame s,8)⟩]

def checkPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+86,5,some (slot s+8,8),none⟩,
   ⟨b+91,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+95,3,none,none⟩,
   ⟨b+98,6,none,none⟩]

def prepareWrite (b : Word) (s : Cpu) (a : Word) : List Observation :=
  [⟨b+104,4,some (slot s,8),none⟩,
   ⟨b+108,3,none,none⟩,
   ⟨b+111,3,none,some (a,1)⟩,
   ⟨b+114,4,none,none⟩,
   ⟨b+118,4,some (s.regs.rsi+56,8),none⟩]

def outerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+122,7,none,none⟩,
   ⟨b+129,2,none,none⟩,
   ⟨b+131,3,none,none⟩,
   ⟨b+134,6,none,none⟩,
   ⟨b+140,2,none,some (a,1)⟩,
   ⟨b+142,4,none,none⟩,
   ⟨b+146,4,none,none⟩,
   ⟨b+150,2,none,none⟩]

def outerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+122,7,none,none⟩,
   ⟨b+129,2,none,none⟩,
   ⟨b+152,2,none,some (a,1)⟩,
   ⟨b+154,4,none,none⟩]

def innerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+213,7,none,none⟩,
   ⟨b+220,2,none,none⟩,
   ⟨b+222,3,none,none⟩,
   ⟨b+225,6,none,none⟩,
   ⟨b+231,2,none,some (a,1)⟩,
   ⟨b+233,4,none,none⟩,
   ⟨b+237,4,none,none⟩,
   ⟨b+241,2,none,none⟩]

def innerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+213,7,none,none⟩,
   ⟨b+220,2,none,none⟩,
   ⟨b+243,2,none,some (a,1)⟩,
   ⟨b+245,4,none,none⟩]

def writeKey (b : Word) (s : Cpu) (q : Request) (a : Word) : List Observation :=
  [⟨b+195,3,none,some (a,1)⟩,
   ⟨b+198,4,none,none⟩,
   ⟨b+202,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+206,3,none,none⟩,
   ⟨b+209,4,some (topicSlot s.regs.rdi q+16,8),none⟩]

def prepareCopy (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+249,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+253,3,none,none⟩,
   ⟨b+256,4,some (topicSlot s.regs.rdi q+16,8),none⟩,
   ⟨b+260,4,none,none⟩]

def copyByte (b : Word) (src : Word) (a : Word) : List Observation :=
  [⟨b+264,3,none,none⟩,
   ⟨b+267,2,none,none⟩,
   ⟨b+269,4,some (src,1),none⟩,
   ⟨b+273,3,none,some (a,1)⟩,
   ⟨b+276,4,none,none⟩,
   ⟨b+280,4,none,none⟩,
   ⟨b+284,4,none,none⟩,
   ⟨b+288,2,none,none⟩]

def copyDone (b : Word) : List Observation :=
  [⟨b+264,3,none,none⟩,
   ⟨b+267,2,none,none⟩]

def prepareData (b : Word) (s : Cpu) : List Observation :=
  [⟨b+158,4,some (s.regs.rsi+64,8),none⟩,
   ⟨b+162,3,none,none⟩,
   ⟨b+165,4,some (s.regs.rsi+56,8),none⟩]

def dataByte (b : Word) (src : Word) (a : Word) : List Observation :=
  [⟨b+169,3,none,none⟩,
   ⟨b+172,2,none,none⟩,
   ⟨b+174,4,some (src,1),none⟩,
   ⟨b+178,3,none,some (a,1)⟩,
   ⟨b+181,4,none,none⟩,
   ⟨b+185,4,none,none⟩,
   ⟨b+189,4,none,none⟩,
   ⟨b+193,2,none,none⟩]

def dataDone (b : Word) : List Observation :=
  [⟨b+169,3,none,none⟩,
   ⟨b+172,2,none,none⟩]

def queuePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+290,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+294,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+298,5,none,some (frame s,8)⟩]

def exitPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+303,2,none,none⟩,
   ⟨b+305,4,none,none⟩,
   ⟨b+309,1,some (s.regs.rsp,8),none⟩]

open GSRpc (steps writes code)

def copies (b src a : Word) : Nat → List Observation
  | 0 => copyDone b
  | n+1 => copyByte b src a ++ copies b (src+1) (a+1) n

def dataCopies (b src a : Word) : Nat → List Observation
  | 0 => dataDone b
  | n+1 => dataByte b src a ++ dataCopies b (src+1) (a+1) n

def before (b : Word) (s : Cpu) (q : Request) :=
  initial b s q ++ steps (innerRound b) (innerRound b) (code (count q)).length ++ saveBody b s ++
    steps (outerRound b) (outerRound b) (code (inner q)).length ++ reservePhase b s

def origin (s : Cpu) (q : Request) := GSSendMsg.address s.regs.rdi q
def dataAt (s : Cpu) (q : Request) := origin s q + 1 + word (code (inner q)).length
def keyAt (s : Cpu) (q : Request) := dataAt s q + word q.content.length
def nameAt (s : Cpu) (q : Request) := keyAt s q + 1 + word (code (count q)).length
def fillPhase (b : Word) (s : Cpu) (q : Request) :=
  prepareWrite b s (origin s q) ++
  writes (outerMore b) (outerLast b) (origin s q+1) (code (inner q)).length ++
  prepareData b s ++ dataCopies b (dataPtr s.regs.rdi q) (dataAt s q) q.content.length ++
  writeKey b s q (keyAt s q) ++
  writes (innerMore b) (innerLast b) (keyAt s q+1) (code (count q)).length ++
  prepareCopy b s q ++ copies b (source s.regs.rdi q) (nameAt s q) q.name.length ++ queuePhase b s

def rpcEvents (b : Word) (s : Cpu) (q : Request) :=
  GSRpc.X86_64.events (b+56272) (nested s) (rpc q)
def pushEvents (b : Word) (s : Cpu) (q : Request) :=
  GSPush.X86_64.events (b-816) (nested s) q.push

def events (b : Word) (s : Cpu) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : Cpu) (resume : Word) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = frame s ∧ ret t = resume

def Dispatch (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment r b t (fillPhase b s q) x ∧
      Passed s x (b+303) ∧ GSPush.X86_64.Boundary r (b-816) x q.push ∧
      GSPush.X86_64.events (b-816) x q.push = pushEvents b s q ∧
      GSPush.X86_64.Run r (b-816) x u q.push

def Body (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  ∃ x y z, Segment r b t (before b s q) x ∧
      Passed s x (b+86) ∧ GSRpc.X86_64.Boundary r (b+56272) x (rpc q) ∧
      GSRpc.X86_64.events (b+56272) x (rpc q) = rpcEvents b s q ∧
      GSRpc.X86_64.Run r (b+56272) x y (rpc q) ∧
      Segment r b y (checkPhase b s) z ∧ Dispatch r b s z u q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ y, Body r b s s y q ∧ Segment r b y (exitPhase b s) t
end Libp2p.GSSendMsg.X86_64
