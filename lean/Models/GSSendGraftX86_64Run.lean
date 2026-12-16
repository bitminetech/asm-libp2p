import Models.GSSendGraftX86_64Contract
namespace Libp2p.GSSendGraft.X86_64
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
  [⟨b+44,4,none,some (s.regs.rsi+56,8)⟩,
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
  [⟨b+176,7,none,none⟩,
   ⟨b+183,2,none,none⟩,
   ⟨b+185,3,none,none⟩,
   ⟨b+188,6,none,none⟩,
   ⟨b+194,2,none,some (a,1)⟩,
   ⟨b+196,4,none,none⟩,
   ⟨b+200,4,none,none⟩,
   ⟨b+204,2,none,none⟩]

def innerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+176,7,none,none⟩,
   ⟨b+183,2,none,none⟩,
   ⟨b+206,2,none,some (a,1)⟩,
   ⟨b+208,4,none,none⟩]

def writeKey (b : Word) (s : Cpu) (q : Request) (a : Word) : List Observation :=
  [⟨b+158,3,none,some (a,1)⟩,
   ⟨b+161,4,none,none⟩,
   ⟨b+165,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+169,3,none,none⟩,
   ⟨b+172,4,some (topicSlot s.regs.rdi q+16,8),none⟩]

def prepareCopy (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+212,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+216,3,none,none⟩,
   ⟨b+219,4,some (topicSlot s.regs.rdi q+16,8),none⟩,
   ⟨b+223,4,none,none⟩]

def copyByte (b : Word) (src : Word) (a : Word) : List Observation :=
  [⟨b+227,3,none,none⟩,
   ⟨b+230,2,none,none⟩,
   ⟨b+232,4,some (src,1),none⟩,
   ⟨b+236,3,none,some (a,1)⟩,
   ⟨b+239,4,none,none⟩,
   ⟨b+243,4,none,none⟩,
   ⟨b+247,4,none,none⟩,
   ⟨b+251,2,none,none⟩]

def copyDone (b : Word) : List Observation :=
  [⟨b+227,3,none,none⟩,
   ⟨b+230,2,none,none⟩]

def queuePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+253,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+257,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+261,5,none,some (frame s,8)⟩]

def exitPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+266,2,none,none⟩,
   ⟨b+268,4,none,none⟩,
   ⟨b+272,1,some (s.regs.rsp,8),none⟩]

open GSRpc (steps writes code)

def copies (b src a : Word) : Nat → List Observation
  | 0 => copyDone b
  | n+1 => copyByte b src a ++ copies b (src+1) (a+1) n

def before (b : Word) (s : Cpu) (q : Request) :=
  initial b s q ++ steps (innerRound b) (innerRound b) (code (count q)).length ++ saveBody b s ++
    steps (outerRound b) (outerRound b) (code (inner q)).length ++ reservePhase b s

def origin (s : Cpu) (q : Request) := GSSendGraft.address s.regs.rdi q
def keyAt (s : Cpu) (q : Request) := origin s q + 1 + word (code (inner q)).length
def nameAt (s : Cpu) (q : Request) := keyAt s q + 1 + word (code (count q)).length
def fillPhase (b : Word) (s : Cpu) (q : Request) :=
  prepareWrite b s (origin s q) ++
  writes (outerMore b) (outerLast b) (origin s q+1) (code (inner q)).length ++
  writeKey b s q (keyAt s q) ++
  writes (innerMore b) (innerLast b) (keyAt s q+1) (code (count q)).length ++
  prepareCopy b s q ++ copies b (source s.regs.rdi q) (nameAt s q) q.name.length ++ queuePhase b s

def rpcEvents (b : Word) (s : Cpu) (q : Request) :=
  GSRpc.X86_64.events (b+55808) (nested s) (rpc q)
def pushEvents (b : Word) (s : Cpu) (q : Request) :=
  GSPush.X86_64.events (b-1280) (nested s) q.push

def events (b : Word) (s : Cpu) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : Cpu) (resume : Word) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = frame s ∧ ret t = resume

def Dispatch (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment r b t (fillPhase b s q) x ∧
      Passed s x (b+266) ∧ GSPush.X86_64.Boundary r (b-1280) x q.push ∧
      GSPush.X86_64.events (b-1280) x q.push = pushEvents b s q ∧
      GSPush.X86_64.Run r (b-1280) x u q.push

def Body (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  ∃ x y z, Segment r b t (before b s q) x ∧
      Passed s x (b+86) ∧ GSRpc.X86_64.Boundary r (b+55808) x (rpc q) ∧
      GSRpc.X86_64.events (b+55808) x (rpc q) = rpcEvents b s q ∧
      GSRpc.X86_64.Run r (b+55808) x y (rpc q) ∧
      Segment r b y (checkPhase b s) z ∧ Dispatch r b s z u q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ y, Body r b s s y q ∧ Segment r b y (exitPhase b s) t
end Libp2p.GSSendGraft.X86_64
