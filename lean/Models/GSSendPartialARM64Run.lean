import Models.GSSendPartialARM64Contract
namespace Libp2p.GSSendPartial.ARM64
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

def sizeKey (b : Word) (d : Word) : List Observation :=
  [(b+24,[.read (d+48) 8]),
   (b+28,[])]

def lengthStart (b : Word) (d : Word) : List Observation :=
  [(b+32,[.read (d+56) 8]),
   (b+36,[]),
   (b+40,[])]

def outerRound (b : Word) : List Observation :=
  [(b+44,[]),
   (b+48,[]),
   (b+52,[])]

def sizeNext (b : Word) : List Observation :=
  [(b+56,[]),
   (b+60,[])]

def reservePhase (b : Word) (s : State) : List Observation :=
  [(b+64,[.read (frame s+24) 8]),
   (b+68,[.write ((arg s)+16) 8]),
   (b+72,[]),
   (b+76,[.write ((arg s)+24) 8]),
   (b+80,[])]

def checkPhase (b : Word) (s : State) : List Observation :=
  [(b+84,[.read (frame s+24) 8]),
   (b+88,[.read ((arg s)+8) 8]),
   (b+92,[])]

def prepareWrite (b : Word) (s : State) : List Observation :=
  [(b+96,[.read (frame s+16) 8]),
   (b+100,[]),
   (b+104,[.read (frame s+32) 8])]

def readKey (b : Word) (d : Word) : List Observation :=
  [(b+108,[.read (d+48) 8]),
   (b+112,[])]

def writeKey (b : Word) (d a : Word) : List Observation :=
  [(b+116,[.write (a) 1]),
   (b+120,[]),
   (b+124,[.read (d+56) 8])]

def outerMore (b : Word) (a : Word) : List Observation :=
  [(b+128,[]),
   (b+132,[]),
   (b+136,[]),
   (b+140,[.write (a) 1]),
   (b+144,[]),
   (b+148,[]),
   (b+152,[])]

def outerLast (b : Word) (a : Word) : List Observation :=
  [(b+128,[]),
   (b+132,[]),
   (b+156,[.write (a) 1]),
   (b+160,[])]

def prepareCopy (b : Word) (d : Word) : List Observation :=
  [(b+164,[.read (d+64) 8]),
   (b+168,[]),
   (b+172,[.read (d+56) 8])]

def copyByte (b : Word) (src a : Word) : List Observation :=
  [(b+176,[]),
   (b+180,[.read (src) 1]),
   (b+184,[.write (a) 1]),
   (b+188,[]),
   (b+192,[]),
   (b+196,[]),
   (b+200,[])]

def copyDone (b : Word) : List Observation :=
  [(b+176,[])]

def writeNext (b : Word) : List Observation :=
  [(b+204,[]),
   (b+208,[])]

def queuePhase (b : Word) (s : State) : List Observation :=
  [(b+212,[.read (frame s+16) 8]),
   (b+216,[.read (frame s+24) 8]),
   (b+220,[.read ((arg s)+40) 8]),
   (b+224,[.write ((arg s)+8) 8]),
   (b+228,[])]

def exitPhase (b : Word) (s : State) : List Observation :=
  [(b+232,[]),
   (b+236,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+240,[])]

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

def before (b : Word) (s : State) (q : Request) :=
  initial b s ++ measure b (arg s) q.parts ++ reservePhase b s

def origin (s : State) (q : Request) := GSSendPartial.address (ptr s) q
def fillPhase (b : Word) (s : State) (q : Request) :=
  prepareWrite b s ++ emitParts b (eventPtr s) (arg s) (origin s q) q.parts ++ queuePhase b s

def rpcEvents (b : Word) (s : State) (q : Request) :=
  GSRpc.ARM64.events (b+7472) (nested s) (rpc q)
def pushEvents (b : Word) (s : State) (q : Request) :=
  GSPush.ARM64.events (b-44448) (nested s) q.push

def events (b : Word) (s : State) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : State) (resume : Word) :=
  ptr t = ptr s ∧ arg t = arg s ∧ t.sp = frame s ∧ t.readReg64 .lr = resume

def Dispatch (b : Word) (s t u : State) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment b t (fillPhase b s q) x ∧
      Passed s x (b+232) ∧ GSPush.ARM64.CallBoundary (b-44448) x q.push ∧
      GSPush.ARM64.events (b-44448) x q.push = pushEvents b s q ∧
      GSPush.ARM64.Run (b-44448) x u q.push

def Body (b : Word) (s t u : State) (q : Request) :=
  ∃ x y z, Segment b t (before b s q) x ∧
      Passed s x (b+84) ∧ GSRpc.ARM64.CallBoundary (b+7472) x (rpc q) ∧
      GSRpc.ARM64.events (b+7472) x (rpc q) = rpcEvents b s q ∧
      GSRpc.ARM64.Run (b+7472) x y (rpc q) ∧
      Segment b y (checkPhase b s) z ∧ Dispatch b s z u q

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ y, Body b s s y q ∧ Segment b y (exitPhase b s) t
end Libp2p.GSSendPartial.ARM64
