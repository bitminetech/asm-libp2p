import Models.YamuxFrameRISCV64Route
import Models.YamuxFrameRISCV64Choose
import Models.YamuxFrameRISCV64Index
import Models.YamuxFrameRISCV64Finish
import Models.YamuxFrameSource
import Models.YamuxFrameRISCV64Nested
import Models.YamuxFrameRISCV64Events
import Requirements.YamuxFrameRISCV64Closing
import Models.YamuxFrameHistory
import Models.YamuxFrameRISCV64Sites
noncomputable section

namespace Libp2p.YamuxFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM




def effects (c : Call) (p : Mapping) : Effects (States c.a) :=
  ⟨writeState c.a,chooseState c p,finishState c p,failState c p⟩

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (effects c p) c.a.state c.a.q (initial c.a (view p s))

def chosenState (c : Call) (p : Mapping) (s : Machine) :=
  chooseState c p c.a.q.stream (initial c.a (view p s))
def flaggedState (c : Call) (p : Mapping) (s : Machine) :=
  writeState c.a (chosenState c p s) (c.a.connection+1480) (flags c.a.q)
def indexedState (c : Call) (p : Mapping) (s : Machine) :=
  writeState c.a (flaggedState c p s) (c.a.connection+1464) (index c.a.q)
def closingState (c : Call) (p : Mapping) (s : Machine) :=
  if kind c.a.q = 0 then writeState c.a (indexedState c p s) (c.a.connection+1472) (amount c.a.q)
  else writeState c.a (indexedState c p s) (c.a.row+64) (c.a.q.sent + amount c.a.q)

structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  malformedInput : (version c.a.q ≠ 0 ∨
      (kind c.a.q ≠ pingKind ∧ (pingKind ≤ kind c.a.q ∨ wire c.a.q = 0))) →
    FailEnvironment c p s (initial c.a (view p s))
  search : selecting c.a.q → ChooseEnvironment c p s
  rejected : selecting c.a.q → lookup c.a.q = -1 → FailEnvironment c p s (chosenState c p s)
  resolve : found c.a.q → IndexEnvironment c p s (flaggedState c p s)
  credit : found c.a.q → kind c.a.q ≠ 0 → ∀ m, indexedState c p s (project c.a m) →
    SourceWord c.a m (c.a.row+64) c.a.q.sent
  window : found c.a.q → kind c.a.q = 0 → ∀ m, indexedState c p s (project c.a m) →
    SourceWord c.a m (c.a.row+72) c.a.q.receive
  overflow : found c.a.q → kind c.a.q = 0 → c.a.q.receive < amount c.a.q →
    FailEnvironment c p s (indexedState c p s)
  source : closing c.a.q → ∀ m, closingState c p s (project c.a m) → FrameData c.a m
  finish : closing c.a.q → FinishEnvironment c p s (closingState c p s)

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

abbrev Nested := Option MuxError.RISCV64.Report
abbrev Record := Machine × Machine × Nested
abbrev Report := List Record

def Piece (c : Call) (p : Mapping) (s u : Machine) (tr : Nested) : Stage → Prop
  | .code ev => tr = none ∧ Segment c.base c.caller s ev u
  | .choose => tr = none ∧ ChooseRun c p s u
  | .resolve => tr = none ∧ IndexRun c p s u
  | .closeFrame => tr = none ∧ FinishRun c p s u
  | .fail => ∃ y, tr = some y ∧ FailRun c p s y u

inductive Path (c : Call) (p : Mapping) : Machine → List Stage → Report → Machine → Prop
  | done (s) : Path c p s [] [] s
  | next {s t u k ks x xs} : Piece c p s t x k → Path c p t ks xs u →
    Path c p s (k :: ks) ((s,t,x) :: xs) u

def Execution (c : Call) (p : Mapping) (s : Machine) (tr : Report) (u : Machine) :=
  Path c p s (route c) tr u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some 0#64 ∧
  (result c p s).2 (project c.a (view p u))

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u


end Libp2p.YamuxFrame.RISCV64
