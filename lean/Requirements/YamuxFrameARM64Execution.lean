import Models.YamuxFrameARM64Route
import Models.YamuxFrameARM64Choose
import Models.YamuxFrameARM64Index
import Models.YamuxFrameARM64Finish
import Models.YamuxFrameSource
import Models.YamuxFrameARM64Nested
import Models.YamuxFrameARM64Events
import Requirements.YamuxFrameARM64Closing
import Models.YamuxFrameHistory
import Models.YamuxFrameARM64Sites

namespace Libp2p.YamuxFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)




def effects (c : Call) : Effects (States c.a) :=
  ⟨writeState c.a,chooseState c,finishState c,failState c⟩

def result (c : Call) (s : State) :=
  reference (effects c) c.a.state c.a.q (initial c.a s.mem)

def chosenState (c : Call) (s : State) :=
  chooseState c c.a.q.stream (initial c.a s.mem)
def flaggedState (c : Call) (s : State) :=
  writeState c.a (chosenState c s) (c.a.connection+1480) (flags c.a.q)
def indexedState (c : Call) (s : State) :=
  writeState c.a (flaggedState c s) (c.a.connection+1464) (index c.a.q)
def closingState (c : Call) (s : State) :=
  if kind c.a.q = 0 then writeState c.a (indexedState c s) (c.a.connection+1472) (amount c.a.q)
  else writeState c.a (indexedState c s) (c.a.row+64) (c.a.q.sent + amount c.a.q)

structure Environment (c : Call) (s : State) : Prop where
  malformedInput : (version c.a.q ≠ 0 ∨
      (kind c.a.q ≠ pingKind ∧ (pingKind ≤ kind c.a.q ∨ wire c.a.q = 0))) →
    FailEnvironment c s (initial c.a s.mem)
  search : selecting c.a.q → ChooseEnvironment c s
  rejected : selecting c.a.q → lookup c.a.q = -1 → FailEnvironment c s (chosenState c s)
  resolve : found c.a.q → IndexEnvironment c s (flaggedState c s)
  credit : found c.a.q → kind c.a.q ≠ 0 → ∀ m, indexedState c s (project c.a m) →
    SourceWord c.a m (c.a.row+64) c.a.q.sent
  window : found c.a.q → kind c.a.q = 0 → ∀ m, indexedState c s (project c.a m) →
    SourceWord c.a m (c.a.row+72) c.a.q.receive
  overflow : found c.a.q → kind c.a.q = 0 → c.a.q.receive < amount c.a.q →
    FailEnvironment c s (indexedState c s)
  source : closing c.a.q → ∀ m, closingState c s (project c.a m) → FrameData c.a m
  finish : closing c.a.q → FinishEnvironment c s (closingState c s)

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

abbrev Nested := Option MuxError.ARM64.Report
abbrev Record := State × State × Nested
abbrev Report := List Record

def Piece (c : Call) (s u : State) (tr : Nested) : Stage → Prop
  | .code ev => tr = none ∧ Segment c.base s ev u
  | .choose => tr = none ∧ ChooseRun c s u
  | .resolve => tr = none ∧ IndexRun c s u
  | .closeFrame => tr = none ∧ FinishRun c s u
  | .fail => ∃ y, tr = some y ∧ FailRun c s y u

inductive Path (c : Call) : State → List Stage → Report → State → Prop
  | done (s) : Path c s [] [] s
  | next {s t u k ks x xs} : Piece c s t x k → Path c t ks xs u →
    Path c s (k :: ks) ((s,t,x) :: xs) u

def Execution (c : Call) (s : State) (tr : Report) (u : State) :=
  Path c s (route c) tr u

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = 0 ∧
  (result c s).2 (project c.a u.mem)

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.YamuxFrame.ARM64
