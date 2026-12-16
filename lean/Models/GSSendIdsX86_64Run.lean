import Models.GSSendIdsX86_64Contract
namespace Libp2p.GSSendIds.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation Within)



def initial (b : Word) (s : Cpu) : List Observation :=
  [⟨b,4,none,none⟩,
   ⟨b+4,4,none,some (slot s,8)⟩,
   ⟨b+8,5,none,some (slot s+8,8)⟩,
   ⟨b+13,5,none,some (slot s+16,8)⟩,
   ⟨b+18,5,none,none⟩]

def lengthStart (b : Word) (d : Word) : List Observation :=
  [⟨b+23,4,some (d+56,8),none⟩,
   ⟨b+27,3,none,none⟩,
   ⟨b+30,4,none,none⟩]

def outerRound (b : Word) : List Observation :=
  [⟨b+34,4,none,none⟩,
   ⟨b+38,4,none,none⟩,
   ⟨b+42,3,none,none⟩,
   ⟨b+45,2,none,none⟩]

def reservePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+47,4,none,some (s.regs.rsi+16,8)⟩,
   ⟨b+51,5,none,none⟩,
   ⟨b+56,4,none,some (s.regs.rsi+24,8)⟩,
   ⟨b+60,5,none,some (frame s,8)⟩]

def checkPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+65,5,some (slot s+8,8),none⟩,
   ⟨b+70,4,some (s.regs.rsi+8,8),none⟩,
   ⟨b+74,3,none,none⟩,
   ⟨b+77,6,none,none⟩]

def prepareWrite (b : Word) (s : Cpu) : List Observation :=
  [⟨b+83,4,some (slot s,8),none⟩,
   ⟨b+87,3,none,none⟩,
   ⟨b+90,5,some (slot s+16,8),none⟩]

def readKey (b : Word) (d : Word) : List Observation :=
  [⟨b+95,4,some (d+48,8),none⟩,
   ⟨b+99,3,none,none⟩,
   ⟨b+102,2,none,none⟩]

def writeKey (b : Word) (d a : Word) : List Observation :=
  [⟨b+104,2,none,some (a,1)⟩,
   ⟨b+106,4,none,none⟩,
   ⟨b+110,4,some (d+56,8),none⟩]

def outerMore (b : Word) (a : Word) : List Observation :=
  [⟨b+114,7,none,none⟩,
   ⟨b+121,2,none,none⟩,
   ⟨b+123,3,none,none⟩,
   ⟨b+126,6,none,none⟩,
   ⟨b+132,2,none,some (a,1)⟩,
   ⟨b+134,4,none,none⟩,
   ⟨b+138,4,none,none⟩,
   ⟨b+142,2,none,none⟩]

def outerLast (b : Word) (a : Word) : List Observation :=
  [⟨b+114,7,none,none⟩,
   ⟨b+121,2,none,none⟩,
   ⟨b+144,2,none,some (a,1)⟩,
   ⟨b+146,4,none,none⟩]

def skipCopy (b : Word) (d : Word) : List Observation :=
  [⟨b+150,4,some (d+64,8),none⟩,⟨b+154,3,none,none⟩,⟨b+157,2,none,none⟩]

def prepareCopy (b : Word) (d : Word) : List Observation :=
  skipCopy b d ++ [⟨b+159,3,none,none⟩,⟨b+162,4,some (d+56,8),none⟩]

def copyByte (b : Word) (src a : Word) : List Observation :=
  [⟨b+166,3,none,none⟩,
   ⟨b+169,2,none,none⟩,
   ⟨b+171,4,some (src,1),none⟩,
   ⟨b+175,3,none,some (a,1)⟩,
   ⟨b+178,4,none,none⟩,
   ⟨b+182,4,none,none⟩,
   ⟨b+186,4,none,none⟩,
   ⟨b+190,2,none,none⟩]

def copyDone (b : Word) : List Observation :=
  [⟨b+166,3,none,none⟩,
   ⟨b+169,2,none,none⟩]

def writeNext (b : Word) : List Observation :=
  [⟨b+192,4,none,none⟩,
   ⟨b+196,2,none,none⟩]

def queuePhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+198,4,some (slot s,8),none⟩,
   ⟨b+202,5,some (slot s+8,8),none⟩,
   ⟨b+207,4,some (s.regs.rsi+40,8),none⟩,
   ⟨b+211,4,none,some (s.regs.rsi+8,8)⟩,
   ⟨b+215,5,none,some (frame s,8)⟩]

def exitPhase (b : Word) (s : Cpu) : List Observation :=
  [⟨b+220,2,none,none⟩,
   ⟨b+222,4,none,none⟩,
   ⟨b+226,1,some (s.regs.rsp,8),none⟩]

open GSRpc (steps writes code)

def copies (b src a : Word) : Nat → List Observation
  | 0 => copyDone b
  | n+1 => copyByte b src a ++ copies b (src+1) (a+1) n

def measure (b : Word) (d : Word) : List Part → List Observation
  | [] => []
  | f::_ => lengthStart b d ++ steps (outerRound b) (outerRound b) (code f.size).length

def emitParts (b : Word) (src d a : Word) : List Part → List Observation
  | [] => readKey b d
  | f::fs => readKey b d ++ writeKey b d a ++
      writes (outerMore b) (outerLast b) (a+1) (code f.size).length ++
      (if f.offset = 0 then skipCopy b d else prepareCopy b d ++
      copies b (src+f.offset) (a+1+word (code f.size).length) f.bytes.length) ++ writeNext b ++
      emitParts b src (d+24) (a+word f.encode.length) fs

def before (b : Word) (s : Cpu) (q : Request) :=
  initial b s ++ measure b s.regs.rsi q.parts ++ reservePhase b s

def origin (s : Cpu) (q : Request) := GSSendIds.address s.regs.rdi q
def fillPhase (b : Word) (s : Cpu) (q : Request) :=
  prepareWrite b s ++ emitParts b (eventPtr s) s.regs.rsi (origin s q) q.parts ++ queuePhase b s

def rpcEvents (b : Word) (s : Cpu) (q : Request) :=
  GSRpc.X86_64.events (b+54704) (nested s) (rpc q)
def pushEvents (b : Word) (s : Cpu) (q : Request) :=
  GSPush.X86_64.events (b-2384) (nested s) q.push

def events (b : Word) (s : Cpu) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : Cpu) (resume : Word) :=
  t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = frame s ∧ ret t = resume

def Dispatch (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment r b t (fillPhase b s q) x ∧
      Passed s x (b+220) ∧ GSPush.X86_64.Boundary r (b-2384) x q.push ∧
      GSPush.X86_64.events (b-2384) x q.push = pushEvents b s q ∧
      GSPush.X86_64.Run r (b-2384) x u q.push

def Body (r : Rights) (b : Word) (s t u : Cpu) (q : Request) :=
  ∃ x y z, Segment r b t (before b s q) x ∧
      Passed s x (b+65) ∧ GSRpc.X86_64.Boundary r (b+54704) x (rpc q) ∧
      GSRpc.X86_64.events (b+54704) x (rpc q) = rpcEvents b s q ∧
      GSRpc.X86_64.Run r (b+54704) x y (rpc q) ∧
      Segment r b y (checkPhase b s) z ∧ Dispatch r b s z u q

def Run (r : Rights) (b : Word) (s t : Cpu) (q : Request) :=
  ∃ y, Body r b s s y q ∧ Segment r b y (exitPhase b s) t
end Libp2p.GSSendIds.X86_64
