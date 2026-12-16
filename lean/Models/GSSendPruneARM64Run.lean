import Models.GSSendPruneARM64Contract
namespace Libp2p.GSSendPrune.ARM64
open Arm64
open PeerRelease.ARM64 (Access Observation Contains)
open VarintLength.ARM64 (ambient)



def initial (b : Word) (s : State) (q : Request) : List Observation :=
  [(b,[.write (frame s) 8,.write (frame s+8) 8]),
   (b+4,[]),
   (b+8,[.write (frame s+16) 8]),
   (b+12,[.write (frame s+24) 8]),
   (b+16,[.read ((arg s)+48) 8]),
   (b+20,[]),
   (b+24,[.read (topicSlot (ptr s) q+16) 8]),
   (b+28,[])]

def innerRound (b : Word) : List Observation :=
  [(b+32,[]),
   (b+36,[]),
   (b+40,[])]

def readBackoff (b : Word) (s : State) : List Observation :=
  [(b+44,[.read ((arg s)+64) 8]),
   (b+48,[])]

def backoffRound (b : Word) : List Observation :=
  [(b+52,[]),
   (b+56,[]),
   (b+60,[])]

def saveBody (b : Word) (s : State) : List Observation :=
  [(b+64,[.write ((arg s)+56) 8]),
   (b+68,[]),
   (b+72,[])]

def outerRound (b : Word) : List Observation :=
  [(b+76,[]),
   (b+80,[]),
   (b+84,[])]

def reservePhase (b : Word) (s : State) : List Observation :=
  [(b+88,[.write ((arg s)+16) 8]),
   (b+92,[]),
   (b+96,[.write ((arg s)+24) 8]),
   (b+100,[])]

def checkPhase (b : Word) (s : State) : List Observation :=
  [(b+104,[.read (frame s+24) 8]),
   (b+108,[.read ((arg s)+8) 8]),
   (b+112,[])]

def prepareWrite (b : Word) (s : State) (a : Word) : List Observation :=
  [(b+116,[.read (frame s+16) 8]),
   (b+120,[]),
   (b+124,[]),
   (b+128,[.write (a) 1]),
   (b+132,[]),
   (b+136,[.read ((arg s)+56) 8])]

def outerMore (b : Word) (a : Word) : List Observation :=
  [(b+140,[]),
   (b+144,[]),
   (b+148,[]),
   (b+152,[.write (a) 1]),
   (b+156,[]),
   (b+160,[]),
   (b+164,[])]

def outerLast (b : Word) (a : Word) : List Observation :=
  [(b+140,[]),
   (b+144,[]),
   (b+168,[.write (a) 1]),
   (b+172,[])]

def innerMore (b : Word) (a : Word) : List Observation :=
  [(b+200,[]),
   (b+204,[]),
   (b+208,[]),
   (b+212,[.write (a) 1]),
   (b+216,[]),
   (b+220,[]),
   (b+224,[])]

def innerLast (b : Word) (a : Word) : List Observation :=
  [(b+200,[]),
   (b+204,[]),
   (b+228,[.write (a) 1]),
   (b+232,[])]

def writeKey (b : Word) (s : State) (q : Request) (a : Word) : List Observation :=
  [(b+176,[]),
   (b+180,[.write (a) 1]),
   (b+184,[]),
   (b+188,[.read ((arg s)+48) 8]),
   (b+192,[]),
   (b+196,[.read (topicSlot (ptr s) q+16) 8])]

def prepareCopy (b : Word) (s : State) (q : Request) : List Observation :=
  [(b+236,[.read ((arg s)+48) 8]),
   (b+240,[]),
   (b+244,[.read (topicSlot (ptr s) q+16) 8]),
   (b+248,[])]

def copyByte (b : Word) (src : Word) (a : Word) : List Observation :=
  [(b+252,[]),
   (b+256,[.read (src) 1]),
   (b+260,[.write (a) 1]),
   (b+264,[]),
   (b+268,[]),
   (b+272,[]),
   (b+276,[])]

def copyDone (b : Word) : List Observation :=
  [(b+252,[])]

def writeBackoff (b : Word) (s : State) (a : Word) : List Observation :=
  [(b+280,[]),
   (b+284,[.write (a) 1]),
   (b+288,[]),
   (b+292,[.read ((arg s)+64) 8])]

def backoffMore (b : Word) (a : Word) : List Observation :=
  [(b+296,[]),
   (b+300,[]),
   (b+304,[]),
   (b+308,[.write (a) 1]),
   (b+312,[]),
   (b+316,[]),
   (b+320,[])]

def backoffLast (b : Word) (a : Word) : List Observation :=
  [(b+296,[]),
   (b+300,[]),
   (b+324,[.write (a) 1]),
   (b+328,[])]

def queuePhase (b : Word) (s : State) : List Observation :=
  [(b+332,[]),
   (b+336,[.read ((arg s)+40) 8]),
   (b+340,[.write ((arg s)+8) 8]),
   (b+344,[])]

def exitPhase (b : Word) (s : State) : List Observation :=
  [(b+348,[]),
   (b+352,[.read (frame s) 8,.read (frame s+8) 8]),
   (b+356,[])]

open GSRpc (steps writes code)

def copies (b src a : Word) : Nat → List Observation
  | 0 => copyDone b
  | n+1 => copyByte b src a ++ copies b (src+1) (a+1) n

def before (b : Word) (s : State) (q : Request) :=
  initial b s q ++ steps (innerRound b) (innerRound b) (code (count q)).length ++ readBackoff b s ++
    steps (backoffRound b) (backoffRound b) (code q.seconds).length ++ saveBody b s ++
    steps (outerRound b) (outerRound b) (code (inner q)).length ++ reservePhase b s

def origin (s : State) (q : Request) := GSSendPrune.address (ptr s) q
def keyAt (s : State) (q : Request) := origin s q + 1 + word (code (inner q)).length
def nameAt (s : State) (q : Request) := keyAt s q + 1 + word (code (count q)).length
def backoffAt (s : State) (q : Request) := nameAt s q + word q.name.length
def fillPhase (b : Word) (s : State) (q : Request) :=
  prepareWrite b s (origin s q) ++
  writes (outerMore b) (outerLast b) (origin s q+1) (code (inner q)).length ++
  writeKey b s q (keyAt s q) ++
  writes (innerMore b) (innerLast b) (keyAt s q+1) (code (count q)).length ++
  prepareCopy b s q ++ copies b (source (ptr s) q) (nameAt s q) q.name.length ++
  writeBackoff b s (backoffAt s q) ++ writes (backoffMore b) (backoffLast b) (backoffAt s q+1) (code q.seconds).length ++ queuePhase b s

def rpcEvents (b : Word) (s : State) (q : Request) :=
  GSRpc.ARM64.events (b+50080) (nested s) (rpc q)
def pushEvents (b : Word) (s : State) (q : Request) :=
  GSPush.ARM64.events (b-1840) (nested s) q.push

def events (b : Word) (s : State) (q : Request) :=
  before b s q ++ rpcEvents b s q ++ checkPhase b s ++
    (if place q = 0 then [] else fillPhase b s q ++ pushEvents b s q) ++
    exitPhase b s

def Passed (s t : State) (resume : Word) :=
  ptr t = ptr s ∧ arg t = arg s ∧ t.sp = frame s ∧ t.readReg64 .lr = resume

def Dispatch (b : Word) (s t u : State) (q : Request) :=
  if place q = 0 then u = t else
    ∃ x, Segment b t (fillPhase b s q) x ∧
      Passed s x (b+348) ∧ GSPush.ARM64.CallBoundary (b-1840) x q.push ∧
      GSPush.ARM64.events (b-1840) x q.push = pushEvents b s q ∧
      GSPush.ARM64.Run (b-1840) x u q.push

def Body (b : Word) (s t u : State) (q : Request) :=
  ∃ x y z, Segment b t (before b s q) x ∧
      Passed s x (b+104) ∧ GSRpc.ARM64.CallBoundary (b+50080) x (rpc q) ∧
      GSRpc.ARM64.events (b+50080) x (rpc q) = rpcEvents b s q ∧
      GSRpc.ARM64.Run (b+50080) x y (rpc q) ∧
      Segment b y (checkPhase b s) z ∧ Dispatch b s z u q

def Run (b : Word) (s t : State) (q : Request) :=
  ∃ y, Body b s s y q ∧ Segment b y (exitPhase b s) t
end Libp2p.GSSendPrune.ARM64
