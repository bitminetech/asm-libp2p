import Models.GSSendSubX86_64Contract
namespace Libp2p.GSSendSub.X86_64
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
  [⟨b+44,4,some (s.regs.rsi+64,8),none⟩,
   ⟨b+48,3,none,none⟩,
   ⟨b+51,3,none,none⟩,
   ⟨b+54,4,some (s.regs.rsi+72,8),none⟩,
   ⟨b+58,3,none,none⟩,
   ⟨b+61,3,none,none⟩,
   ⟨b+64,4,some (s.regs.rsi+56,8),none⟩,
   ⟨b+68,4,none,none⟩]

def outerRound (b : Word) : List Observation :=
  [⟨b+72,4,none,none⟩,
   ⟨b+76,4,none,none⟩,
   ⟨b+80,3,none,none⟩,
   ⟨b+83,2,none,none⟩]

def reservePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+85,4,none,some (s.regs.rsi+16,8)⟩,
   ⟨b+89,5,none,none⟩,
   ⟨b+94,4,none,some (s.regs.rsi+24,8)⟩,
   ⟨b+98,5,none,some (frame s,8)⟩]

def checkPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+103,5,some (slot s+8,8),none⟩,
   ⟨b+108,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+112,3,none,none⟩,
   ⟨b+115,6,none,none⟩]

def prepareWrite (b : Word) (s : Cpu) (a : Word) : List Observation :=
  [⟨b+121,4,some (slot s,8),none⟩,
   ⟨b+125,3,none,none⟩,
   ⟨b+128,3,none,some (a,1)⟩,
   ⟨b+131,4,none,none⟩,
   ⟨b+135,4,some (s.regs.rsi+56,8),none⟩]

def outerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+139,7,none,none⟩,
   ⟨b+146,2,none,none⟩,
   ⟨b+148,3,none,none⟩,
   ⟨b+151,6,none,none⟩,
   ⟨b+157,2,none,some (a,1)⟩,
   ⟨b+159,4,none,none⟩,
   ⟨b+163,4,none,none⟩,
   ⟨b+167,2,none,none⟩]

def outerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+139,7,none,none⟩,
   ⟨b+146,2,none,none⟩,
   ⟨b+169,2,none,some (a,1)⟩,
   ⟨b+171,4,none,none⟩]

def innerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+193,7,none,none⟩,
   ⟨b+200,2,none,none⟩,
   ⟨b+202,3,none,none⟩,
   ⟨b+205,6,none,none⟩,
   ⟨b+211,2,none,some (a,1)⟩,
   ⟨b+213,4,none,none⟩,
   ⟨b+217,4,none,none⟩,
   ⟨b+221,2,none,none⟩]

def innerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+193,7,none,none⟩,
   ⟨b+200,2,none,none⟩,
   ⟨b+223,2,none,some (a,1)⟩,
   ⟨b+225,4,none,none⟩]

def writeKey (b : Word) (s : Cpu) (q : Request) (a : Word) : List Observation :=
  [⟨b+175,3,none,some (a,1)⟩,
   ⟨b+178,4,none,none⟩,
   ⟨b+182,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+186,3,none,none⟩,
   ⟨b+189,4,some (topicSlot s.regs.rdi q+16,8),none⟩]

def prepareCopy (b : Word) (s : Cpu) (q : Request) : List Observation :=
  [⟨b+229,4,some (s.regs.rsi+48,8),none⟩,
   ⟨b+233,3,none,none⟩,
   ⟨b+236,4,some (topicSlot s.regs.rdi q+16,8),none⟩,
   ⟨b+240,4,none,none⟩]

def copyByte (b : Word) (src : Word) (a : Word) : List Observation :=
  [⟨b+244,3,none,none⟩,
   ⟨b+247,2,none,none⟩,
   ⟨b+249,4,some (src,1),none⟩,
   ⟨b+253,3,none,some (a,1)⟩,
   ⟨b+256,4,none,none⟩,
   ⟨b+260,4,none,none⟩,
   ⟨b+264,4,none,none⟩,
   ⟨b+268,2,none,none⟩]

def copyDone (b : Word) : List Observation :=
  [⟨b+244,3,none,none⟩,
   ⟨b+247,2,none,none⟩]

def wantCheck (b : Word) (s : Cpu) : List Observation :=
  [⟨b+270,4,some (s.regs.rsi+64,8),none⟩,
   ⟨b+274,3,none,none⟩,
   ⟨b+277,2,none,none⟩]

def wantWrite (b : Word) (a : Word) : List Observation :=
  [⟨b+279,3,none,some (a,1)⟩,
   ⟨b+282,4,none,none⟩,
   ⟨b+286,2,none,some (a+1,1)⟩,
   ⟨b+288,4,none,none⟩]

def sendCheck (b : Word) (s : Cpu) : List Observation :=
  [⟨b+292,4,some (s.regs.rsi+72,8),none⟩,
   ⟨b+296,3,none,none⟩,
   ⟨b+299,2,none,none⟩]

def sendWrite (b : Word) (a : Word) : List Observation :=
  [⟨b+301,3,none,some (a,1)⟩,
   ⟨b+304,4,none,none⟩,
   ⟨b+308,2,none,some (a+1,1)⟩,
   ⟨b+310,4,none,none⟩]

def queuePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+314,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+318,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+322,5,none,some (frame s,8)⟩]

def exitPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+327,2,none,none⟩,
   ⟨b+329,4,none,none⟩,
   ⟨b+333,1,some (s.regs.rsp,8),none⟩]

open GSRpc (steps writes code)

def copies (b src a : Word) : Nat → List Observation
  | 0 => copyDone b
  | n+1 => copyByte b src a ++ copies b (src+1) (a+1) n

def before (b : Word) (s : Cpu) (q : Request) :=
  initial b s q ++ steps (innerRound b) (innerRound b) (code (count q)).length ++ saveBody b s ++
    steps (outerRound b) (outerRound b) (code (inner q)).length ++ reservePhase b s

def origin (s : Cpu) (q : Request) := GSSendSub.address s.regs.rdi q
def keyAt (s : Cpu) (q : Request) := origin s q + 1 + word (code (inner q)).length
def nameAt (s : Cpu) (q : Request) := keyAt s q + 1 + word (code (count q)).length
def options (b : Word) (s : Cpu) (q : Request) (a : Word) :=
  wantCheck b s ++ (if wants q then wantWrite b a else []) ++
  sendCheck b s ++ (if sends q then sendWrite b (a+word (optionBytes 3 (wants q)).length) else [])

def fillPhase (b : Word) (s : Cpu) (q : Request) :=
  prepareWrite b s (origin s q) ++
  writes (outerMore b) (outerLast b) (origin s q+1) (code (inner q)).length ++
  writeKey b s q (keyAt s q) ++
  writes (innerMore b) (innerLast b) (keyAt s q+1) (code (count q)).length ++
  prepareCopy b s q ++ copies b (source s.regs.rdi q) (nameAt s q) q.name.length ++
  options b s q (nameAt s q+word q.name.length) ++ queuePhase b s

def rpcEvents (b : Word) (s : Cpu) (q : Request) :=
  GSRpc.X86_64.events (b+56720) (nested s) (rpc q)
def pushEvents (b : Word) (s : Cpu) (q : Request) :=
  GSPush.X86_64.events (b-368) (nested s) q.push

def events (b : Word) (s : Cpu) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : Cpu) (resume : Word) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = frame s ∧ ret t = resume

def Dispatch (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment r b t (fillPhase b s q) x ∧
      Passed s x (b+327) ∧ GSPush.X86_64.Boundary r (b-368) x q.push ∧
      GSPush.X86_64.events (b-368) x q.push = pushEvents b s q ∧
      GSPush.X86_64.Run r (b-368) x u q.push

def Body (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  ∃ x y z, Segment r b t (before b s q) x ∧
      Passed s x (b+103) ∧ GSRpc.X86_64.Boundary r (b+56720) x (rpc q) ∧
      GSRpc.X86_64.events (b+56720) x (rpc q) = rpcEvents b s q ∧
      GSRpc.X86_64.Run r (b+56720) x y (rpc q) ∧
      Segment r b y (checkPhase b s) z ∧ Dispatch r b s z u q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ y, Body r b s s y q ∧ Segment r b y (exitPhase b s) t
end Libp2p.GSSendSub.X86_64
