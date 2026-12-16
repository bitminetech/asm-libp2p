import Models.GSSendPartialX86_64Contract
namespace Libp2p.GSSendPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)



def initial (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,4,none,some (slot s,8)⟩,
   ⟨b+8,5,none,some (slot s+8,8)⟩,
   ⟨b+13,5,none,some (slot s+16,8)⟩,
   ⟨b+18,5,none,none⟩]

def sizeKey (b : Word) (d : Word) : List Observation :=
  [⟨b+23,4,some (d+48,8),none⟩,
   ⟨b+27,3,none,none⟩,
   ⟨b+30,2,none,none⟩]

def lengthStart (b : Word) (d : Word) : List Observation :=
  [⟨b+32,4,some (d+56,8),none⟩,
   ⟨b+36,3,none,none⟩,
   ⟨b+39,4,none,none⟩]

def outerRound (b : Word) : List Observation :=
  [⟨b+43,4,none,none⟩,
   ⟨b+47,4,none,none⟩,
   ⟨b+51,3,none,none⟩,
   ⟨b+54,2,none,none⟩]

def sizeNext (b : Word) : List Observation :=
  [⟨b+56,4,none,none⟩,
   ⟨b+60,2,none,none⟩]

def reservePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+62,5,some (slot s+8,8),none⟩,
   ⟨b+67,4,none,some (s.regs.rsi+16,8)⟩,
   ⟨b+71,5,none,none⟩,
   ⟨b+76,4,none,some (s.regs.rsi+24,8)⟩,
   ⟨b+80,5,none,some (frame s,8)⟩]

def checkPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+85,5,some (slot s+8,8),none⟩,
   ⟨b+90,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+94,3,none,none⟩,
   ⟨b+97,6,none,none⟩]

def prepareWrite (b : Word) (s : Cpu) : List Observation :=
  [⟨b+103,4,some (slot s,8),none⟩,
   ⟨b+107,3,none,none⟩,
   ⟨b+110,5,some (slot s+16,8),none⟩]

def readKey (b : Word) (d : Word) : List Observation :=
  [⟨b+115,4,some (d+48,8),none⟩,
   ⟨b+119,3,none,none⟩,
   ⟨b+122,2,none,none⟩]

def writeKey (b : Word) (d a : Word) : List Observation :=
  [⟨b+124,2,none,some (a,1)⟩,
   ⟨b+126,4,none,none⟩,
   ⟨b+130,4,some (d+56,8),none⟩]

def outerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+134,7,none,none⟩,
   ⟨b+141,2,none,none⟩,
   ⟨b+143,3,none,none⟩,
   ⟨b+146,6,none,none⟩,
   ⟨b+152,2,none,some (a,1)⟩,
   ⟨b+154,4,none,none⟩,
   ⟨b+158,4,none,none⟩,
   ⟨b+162,2,none,none⟩]

def outerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+134,7,none,none⟩,
   ⟨b+141,2,none,none⟩,
   ⟨b+164,2,none,some (a,1)⟩,
   ⟨b+166,4,none,none⟩]

def prepareCopy (b : Word) (d : Word) : List Observation :=
  [⟨b+170,4,some (d+64,8),none⟩,
   ⟨b+174,3,none,none⟩,
   ⟨b+177,4,some (d+56,8),none⟩]

def copyByte (b : Word) (src a : Word) : List Observation :=
  [⟨b+181,3,none,none⟩,
   ⟨b+184,2,none,none⟩,
   ⟨b+186,4,some (src,1),none⟩,
   ⟨b+190,3,none,some (a,1)⟩,
   ⟨b+193,4,none,none⟩,
   ⟨b+197,4,none,none⟩,
   ⟨b+201,4,none,none⟩,
   ⟨b+205,2,none,none⟩]

def copyDone (b : Word) : List Observation :=
  [⟨b+181,3,none,none⟩,
   ⟨b+184,2,none,none⟩]

def writeNext (b : Word) : List Observation :=
  [⟨b+207,4,none,none⟩,
   ⟨b+211,2,none,none⟩]

def queuePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+213,4,some (slot s,8),none⟩,
   ⟨b+217,5,some (slot s+8,8),none⟩,
   ⟨b+222,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+226,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+230,5,none,some (frame s,8)⟩]

def exitPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+235,2,none,none⟩,
   ⟨b+237,4,none,none⟩,
   ⟨b+241,1,some (s.regs.rsp,8),none⟩]

open GSRpc (steps writes code)

def copies (b src a : Word) : Nat → List Observation
  | 0 => copyDone b
  | n+1 => copyByte b src a ++ copies b (src+1) (a+1) n

def measure (b : Word) (d : Word) : List Part → List Observation
  | [] => sizeKey b d
  | f::fs => sizeKey b d ++ lengthStart b d ++
      steps (outerRound b) (outerRound b) (code f.size).length ++ sizeNext b ++ measure b (d+24) fs

def emitParts (b : Word) (src d a : Word) : List Part → List Observation
  | [] => readKey b d
  | f::fs => readKey b d ++ writeKey b d a ++
      writes (outerMore b) (outerLast b) (a+1) (code f.size).length ++ prepareCopy b d ++
      copies b (src+f.offset) (a+1+word (code f.size).length) f.bytes.length ++ writeNext b ++
      emitParts b src (d+24) (a+word f.encode.length) fs

def before (b : Word) (s : Cpu) (q : Request) :=
  initial b s ++ measure b s.regs.rsi q.parts ++ reservePhase b s

def origin (s : Cpu) (q : Request) := GSSendPartial.address s.regs.rdi q
def fillPhase (b : Word) (s : Cpu) (q : Request) :=
  prepareWrite b s ++ emitParts b (eventPtr s) s.regs.rsi (origin s q) q.parts ++ queuePhase b s

def rpcEvents (b : Word) (s : Cpu) (q : Request) :=
  GSRpc.X86_64.events (b+8896) (nested s) (rpc q)
def pushEvents (b : Word) (s : Cpu) (q : Request) :=
  GSPush.X86_64.events (b-48192) (nested s) q.push

def events (b : Word) (s : Cpu) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : Cpu) (resume : Word) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = frame s ∧ ret t = resume

def Dispatch (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment r b t (fillPhase b s q) x ∧
      Passed s x (b+235) ∧ GSPush.X86_64.Boundary r (b-48192) x q.push ∧
      GSPush.X86_64.events (b-48192) x q.push = pushEvents b s q ∧
      GSPush.X86_64.Run r (b-48192) x u q.push

def Body (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  ∃ x y z, Segment r b t (before b s q) x ∧
      Passed s x (b+85) ∧ GSRpc.X86_64.Boundary r (b+8896) x (rpc q) ∧
      GSRpc.X86_64.events (b+8896) x (rpc q) = rpcEvents b s q ∧
      GSRpc.X86_64.Run r (b+8896) x y (rpc q) ∧
      Segment r b y (checkPhase b s) z ∧ Dispatch r b s z u q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ y, Body r b s s y q ∧ Segment r b y (exitPhase b s) t
end Libp2p.GSSendPartial.X86_64
