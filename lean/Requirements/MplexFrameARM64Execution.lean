import Models.MplexFrameARM64Route
import Models.MplexFrameARM64Find
import Models.MplexFrameARM64Create
import Models.MplexFrameARM64Reset
import Models.MplexFrameARM64Index
import Models.MplexFrameARM64Finish
import Models.MplexFrameSource
import Models.MplexFrameARM64Nested
import Models.MplexFrameARM64Events
import Requirements.MplexFrameARM64Closing
import Models.MplexFrameHistory
import Models.MplexFrameARM64Sites

namespace Libp2p.MplexFrame.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)




def effects (c : Call) : Effects (States c.a) :=
  ⟨writeState c.a,createState c,resetState c,finishState c,failState c⟩

def result (c : Call) (s : State) :=
  reference (effects c) c.a.state c.a.q (initial c.a s.mem)

def createdState (c : Call) (s : State) :=
  createState c c.a.q.stream (preparedState c.a s.mem)
def indexedState (c : Call) (s : State) :=
  writeState c.a (preparedState c.a s.mem) (c.a.connection+1464) (index c.a.q)
def signaledState (c : Call) (s : State) :=
  writeState c.a (indexedState c s) (c.a.connection+1480) (signal c.a.q)

structure Environment (c : Call) (s : State) : Prop where
  malformedInput : malformed c.a.q = true →
    FailEnvironment c s (initial c.a s.mem)
  search : malformed c.a.q = false → FindEnvironment c s
  duplicate : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q ≠ 0 →
    FailEnvironment c s (preparedState c.a s.mem)
  create : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q = 0 →
    CreateEnvironment c s
  reset : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q = 0 →
    StreamNew.slot c.a.q.stream = 0 → ResetEnvironment c s (createdState c s)
  resolve : malformed c.a.q = false → flag c.a.q ≠ 0 → lookup c.a.q ≠ 0 →
    IndexEnvironment c s
  source : closing c.a.q → ∀ m, signaledState c s (project c.a m) → FrameData c.a m
  finish : closing c.a.q → FinishEnvironment c s (signaledState c s)

inductive Stage where
  | code (events : List Observation)
  | find | create | reset | resolve | closeFrame | fail

def failurePath (c : Call) : List Stage :=
  [.code (failureArgsEvents c ++ failCallEvents c),.fail]
def resetPath (c : Call) : List Stage :=
  [.code (resetWordsEvents c ++ resetArgsEvents c ++ resetCallEvents c),.reset,.code (afterResetEvents c)]
def createPath (c : Call) : List Stage :=
  [.code (createArgsEvents c ++ createCallEvents c),.create,.code (getSlotEvents c ++ createdEvents c)] ++
    if StreamNew.slot c.a.q.stream = 0 then resetPath c else []
def newPath (c : Call) : List Stage :=
  [.code (duplicateEvents c)] ++ if lookup c.a.q = 0 then createPath c else failurePath c
def finishPath (c : Call) : List Stage :=
  [.code (formEvents c ++ finishArgsEvents c ++ finishFrameCallEvents c),.closeFrame,.code (afterFinishEvents c)]
def signalEvents (c : Call) :=
  let ev := if (flag c.a.q).toNat < 5 then isResetEvents c ++ finValueEvents c ++ afterFinEvents c
            else isResetEvents c ++ rstValueEvents c
  ev ++ setSignalEvents c ++ signalLengthEvents c ++ deferSignalEvents c
def signalPath (c : Call) : List Stage :=
  [.code (signalEvents c)] ++ if c.a.q.length = 0 then finishPath c else []
def payloadEvents (c : Call) :=
  let ev := dataLengthEvents c ++ hasDataEvents c
  if c.a.q.length = 0 then ev ++ dropIndexEvents c ++ afterDataEvents c else ev
def resolvePath (c : Call) : List Stage :=
  [.code (indexArgsEvents c ++ slotIndexCallEvents c),.resolve,
    .code (setIndexEvents c ++ dataFlagEvents c ++ signaledEvents c)] ++
    if (flag c.a.q).toNat < 3 then [.code (payloadEvents c)] else signalPath c
def existingPath (c : Call) : List Stage :=
  [.code (missingEvents c)] ++ if lookup c.a.q = 0 then [] else resolvePath c
def searchPath (c : Call) : List Stage :=
  [.code (setupEvents c),.find,.code (getMatchEvents c ++ existingEvents c)] ++
    if flag c.a.q = 0 then newPath c else existingPath c
def route (c : Call) : List Stage :=
  [.code (validateEvents c)] ++ (if malformed c.a.q then failurePath c else searchPath c) ++
    [.code (restoreEvents c)]

abbrev Nested := Option MuxError.ARM64.Report
abbrev Record := State × State × Nested
abbrev Report := List Record

def Piece (c : Call) (s u : State) (tr : Nested) : Stage → Prop
  | .code ev => tr = none ∧ Segment c.base s ev u
  | .find => tr = none ∧ FindRun c s u
  | .create => tr = none ∧ CreateRun c s u
  | .reset => tr = none ∧ ResetRun c s u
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


end Libp2p.MplexFrame.ARM64
