import Models.YamuxFrameX86_64Route
import Models.YamuxFrameX86_64Choose
import Models.YamuxFrameX86_64Index
import Models.YamuxFrameX86_64Finish
import Models.YamuxFrameSource
import Models.YamuxFrameX86_64Nested
import Models.YamuxFrameX86_64Events
import Requirements.YamuxFrameX86_64Closing
import Models.YamuxFrameHistory
import Models.YamuxFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.YamuxFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)




def effects (c : Call) : Effects (States c.a) :=
  ⟨writeState c.a,chooseState c,finishState c,failState c⟩

def result (c : Call) (s : Cpu) :=
  reference (effects c) c.a.state c.a.q (initial c.a (byteView s.mem))

def chosenState (c : Call) (s : Cpu) :=
  chooseState c c.a.q.stream (initial c.a (byteView s.mem))
def flaggedState (c : Call) (s : Cpu) :=
  writeState c.a (chosenState c s) (c.a.connection+1480) (flags c.a.q)
def indexedState (c : Call) (s : Cpu) :=
  writeState c.a (flaggedState c s) (c.a.connection+1464) (index c.a.q)
def closingState (c : Call) (s : Cpu) :=
  if kind c.a.q = 0 then writeState c.a (indexedState c s) (c.a.connection+1472) (amount c.a.q)
  else writeState c.a (indexedState c s) (c.a.row+64) (c.a.q.sent + amount c.a.q)

structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  malformedInput : (version c.a.q ≠ 0 ∨
      (kind c.a.q ≠ pingKind ∧ (pingKind ≤ kind c.a.q ∨ wire c.a.q = 0))) →
    FailEnvironment rights c s (initial c.a (byteView s.mem))
  search : selecting c.a.q → ChooseEnvironment rights c s
  rejected : selecting c.a.q → lookup c.a.q = -1 → FailEnvironment rights c s (chosenState c s)
  resolve : found c.a.q → IndexEnvironment c s (flaggedState c s)
  credit : found c.a.q → kind c.a.q ≠ 0 → ∀ m, indexedState c s (project c.a m) →
    SourceWord c.a m (c.a.row+64) c.a.q.sent
  window : found c.a.q → kind c.a.q = 0 → ∀ m, indexedState c s (project c.a m) →
    SourceWord c.a m (c.a.row+72) c.a.q.receive
  overflow : found c.a.q → kind c.a.q = 0 → c.a.q.receive < amount c.a.q →
    FailEnvironment rights c s (indexedState c s)
  source : closing c.a.q → ∀ m, closingState c s (project c.a m) → FrameData c.a m
  finish : closing c.a.q → FinishEnvironment rights c s (closingState c s)

inductive Stage where
  | code (events : List Observation)
  | choose | resolve | closeFrame | fail

def failurePath (c : Call) : List Stage :=
  [.code (failureArgsEvents c ++ failCallEvents c),.fail]
def finishPath (c : Call) : List Stage :=
  [.code (formEvents c ++ finishArgsEvents c ++ finishFrameCallEvents c),.closeFrame,.code (afterFinishEvents c)]
def dataPath (c : Call) : List Stage :=
  [.code (getWindowEvents c ++ enoughEvents c)] ++
  if c.a.q.receive < amount c.a.q then [.code (overflowEvents c)] ++ failurePath c
  else [.code (setLengthEvents c ++ hasDataEvents c)] ++
    if amount c.a.q = 0 then [.code (afterDataEvents c)] ++ finishPath c else []
def resolvePath (c : Call) : List Stage :=
  [.code (indexArgsEvents c ++ slotIndexCallEvents c),.resolve,
    .code (setIndexEvents c ++ getSlotEvents c ++ windowEvents c)] ++
    if kind c.a.q = 0 then dataPath c else [.code (addCreditEvents c)] ++ finishPath c
def absentPath (c : Call) : List Stage :=
  [.code (dropIndexEvents c ++ getTypeEvents c ++ noLengthEvents c)] ++
    if kind c.a.q = 0 then [.code (dropLengthEvents c ++ afterAbsentEvents c)] else []
def selectedPath (c : Call) : List Stage :=
  [.code (setFlagsEvents c ++ absentEvents c)] ++
    if lookup c.a.q = 0 then absentPath c else resolvePath c
def searchPath (c : Call) : List Stage :=
  [.code (chooseArgsEvents c ++ chooseCallEvents c),.choose,.code (getMatchEvents c ++ rejectedEvents c)] ++
    if lookup c.a.q = -1 then failurePath c else selectedPath c
def enqueueEvents (c : Call) :=
  let ev := if c.a.q.count.toNat < 2 then
              oddFirstEvents c ++ (if c.a.q.count = 0 then ping0Events c ++ firstQueuedEvents c
                else ping1Events c ++ secondQueuedEvents c)
            else oddLastEvents c ++ (if c.a.q.count = 2 then ping2Events c ++ thirdQueuedEvents c
                else ping3Events c)
  upperEvents c ++ ev ++ bumpCountEvents c ++ afterPingEvents c
def pingPath (c : Call) : List Stage :=
  [.code (testSynEvents c ++ noSynEvents c)] ++
  if flags c.a.q &&& synBit = 0 then [] else
    [.code (getCountEvents c ++ fullEvents c)] ++
    if 4 ≤ c.a.q.count.toNat then [] else [.code (enqueueEvents c)]
def checkPath (c : Call) : List Stage :=
  [.code (badTypeEvents c)] ++
    if pingKind ≤ kind c.a.q then failurePath c else
    [.code (fetchIDEvents c ++ zeroIDEvents c)] ++
      if wire c.a.q = 0 then failurePath c else searchPath c
def headerPath (c : Call) : List Stage :=
  [.code (typeFlagsEvents c ++ streamIDEvents c ++ sizeBytesEvents c ++ isPingEvents c)] ++
    if kind c.a.q = pingKind then pingPath c else checkPath c
def bodyPath (c : Call) : List Stage :=
  [.code (leadEvents c ++ versionByteEvents c ++ badVersionEvents c)] ++
    if version c.a.q ≠ 0 then failurePath c else headerPath c
def route (c : Call) : List Stage :=
  bodyPath c ++ [.code (restoreEvents c)]

abbrev Nested := Option MuxError.X86_64.Report
abbrev Record := Cpu × Cpu × Nested
abbrev Report := List Record

def Piece (rights : Rights) (c : Call) (s u : Cpu) (tr : Nested) : Stage → Prop
  | .code ev => tr = none ∧ Segment rights c.base s ev u
  | .choose => tr = none ∧ ChooseRun rights c s u
  | .resolve => tr = none ∧ IndexRun c s u
  | .closeFrame => tr = none ∧ FinishRun rights c s u
  | .fail => ∃ y, tr = some y ∧ FailRun rights c s y u

inductive Path (rights : Rights) (c : Call) : Cpu → List Stage → Report → Cpu → Prop
  | done (s) : Path rights c s [] [] s
  | next {s t u k ks x xs} : Piece rights c s t x k → Path rights c t ks xs u →
    Path rights c s (k :: ks) ((s,t,x) :: xs) u

def Execution (rights : Rights) (c : Call) (s : Cpu) (tr : Report) (u : Cpu) :=
  Path rights c s (route c) tr u

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = 0 ∧
  (result c s).2 (project c.a (byteView u.mem))

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.YamuxFrame.X86_64
