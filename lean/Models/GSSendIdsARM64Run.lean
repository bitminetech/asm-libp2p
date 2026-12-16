import Models.GSSendIdsARM64Contract
namespace Libp2p.GSSendIds.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)



def initial (b : Word) (s : State) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[.write (frame s+24) 8]),
   (b+16,[.write (frame s+32) 8]),
   (b+20,[])]

def lengthStart (b : Word) (d : Word) : List Observation :=
  [(b+24,[.read (d+56) 8]),
   (b+28,[]),
   (b+32,[])]

def outerRound (b : Word) : List Observation :=
  [(b+36,[]),
   (b+40,[]),
   (b+44,[])]

def reservePhase (b : Word) (s : State) : List Observation :=
  [(b+48,[.write ((arg s)+16) 8]),
   (b+52,[]),
   (b+56,[.write ((arg s)+24) 8]),
   (b+60,[])]

def checkPhase (b : Word) (s : State) : List Observation :=
  [(b+64,[.read (frame s+24) 8]),
   (b+68,[.read ((arg s)+8) 8]),
   (b+72,[])]

def prepareWrite (b : Word) (s : State) : List Observation :=
  [(b+76,[.read (frame s+16) 8]),
   (b+80,[]),
   (b+84,[.read (frame s+32) 8])]

def readKey (b : Word) (d : Word) : List Observation :=
  [(b+88,[.read (d+48) 8]),
   (b+92,[])]

def writeKey (b : Word) (d a : Word) : List Observation :=
  [(b+96,[.write (a) 1]),
   (b+100,[]),
   (b+104,[.read (d+56) 8])]

def outerMore (b : Word) (a : Word) : List Observation :=
  [(b+108,[]),
   (b+112,[]),
   (b+116,[]),
   (b+120,[.write (a) 1]),
   (b+124,[]),
   (b+128,[]),
   (b+132,[])]

def outerLast (b : Word) (a : Word) : List Observation :=
  [(b+108,[]),
   (b+112,[]),
   (b+136,[.write (a) 1]),
   (b+140,[])]

def skipCopy (b : Word) (d : Word) : List Observation :=
  [(b+144,[.read (d+64) 8]),(b+148,[])]

def prepareCopy (b : Word) (d : Word) : List Observation :=
  skipCopy b d ++ [(b+152,[]),(b+156,[.read (d+56) 8])]

def copyByte (b : Word) (src a : Word) : List Observation :=
  [(b+160,[]),
   (b+164,[.read (src) 1]),
   (b+168,[.write (a) 1]),
   (b+172,[]),
   (b+176,[]),
   (b+180,[]),
   (b+184,[])]

def copyDone (b : Word) : List Observation :=
  [(b+160,[])]

def writeNext (b : Word) : List Observation :=
  [(b+188,[]),
   (b+192,[])]

def queuePhase (b : Word) (s : State) : List Observation :=
  [(b+196,[.read (frame s+16) 8]),
   (b+200,[.read (frame s+24) 8]),
   (b+204,[.read ((arg s)+40) 8]),
   (b+208,[.write ((arg s)+8) 8]),
   (b+212,[])]

def exitPhase (b : Word) (s : State) : List Observation :=
  [(b+216,[]),
   (b+220,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+224,[])]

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

def before (b : Word) (s : State) (q : Request) :=
  initial b s ++ measure b (arg s) q.parts ++ reservePhase b s

def origin (s : State) (q : Request) := GSSendIds.address (ptr s) q
def fillPhase (b : Word) (s : State) (q : Request) :=
  prepareWrite b s ++ emitParts b (eventPtr s) (arg s) (origin s q) q.parts ++ queuePhase b s

def rpcEvents (b : Word) (s : State) (q : Request) :=
  GSRpc.ARM64.events (b+49520) (nested s) (rpc q)
def pushEvents (b : Word) (s : State) (q : Request) :=
  GSPush.ARM64.events (b-2400) (nested s) q.push

def events (b : Word) (s : State) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : State) (resume : Word) :=
  ptr t = ptr s ∧ arg t = arg s ∧ t.sp = frame s ∧ t.readReg64 .lr = resume

def Dispatch (b : Word) (s t u : State) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment b t (fillPhase b s q) x ∧
      Passed s x (b+216) ∧ GSPush.ARM64.CallBoundary (b-2400) x q.push ∧
      GSPush.ARM64.events (b-2400) x q.push = pushEvents b s q ∧
      GSPush.ARM64.Run (b-2400) x u q.push

def Body (b : Word) (s t u : State) (q : Request) :=
  ∃ x y z, Segment b t (before b s q) x ∧
      Passed s x (b+64) ∧ GSRpc.ARM64.CallBoundary (b+49520) x (rpc q) ∧
      GSRpc.ARM64.events (b+49520) x (rpc q) = rpcEvents b s q ∧
      GSRpc.ARM64.Run (b+49520) x y (rpc q) ∧
      Segment b y (checkPhase b s) z ∧ Dispatch b s z u q

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ y, Body b s s y q ∧ Segment b y (exitPhase b s) t
end Libp2p.GSSendIds.ARM64
