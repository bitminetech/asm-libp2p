import Models.MplexFrameRISCV64Route
import Models.MplexFrameRISCV64Find
import Models.MplexFrameRISCV64Create
import Models.MplexFrameRISCV64Reset
import Models.MplexFrameRISCV64Index
import Models.MplexFrameRISCV64Finish
import Models.MplexFrameSource
import Models.MplexFrameRISCV64Nested
import Models.MplexFrameRISCV64Events
import Requirements.MplexFrameRISCV64Closing
import Models.MplexFrameHistory
import Models.MplexFrameRISCV64Sites
noncomputable section

namespace Libp2p.MplexFrame.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM




def effects (c : Call) (p : Mapping) : Effects (States c.a) :=
  ⟨writeState c.a,createState c p,resetState c p,finishState c p,failState c p⟩

def result (c : Call) (p : Mapping) (s : Machine) :=
  reference (effects c p) c.a.state c.a.q (initial c.a (view p s))

def createdState (c : Call) (p : Mapping) (s : Machine) :=
  createState c p c.a.q.stream (preparedState c.a (view p s))
def indexedState (c : Call) (p : Mapping) (s : Machine) :=
  writeState c.a (preparedState c.a (view p s)) (c.a.connection+1464) (index c.a.q)
def signaledState (c : Call) (p : Mapping) (s : Machine) :=
  writeState c.a (indexedState c p s) (c.a.connection+1480) (signal c.a.q)

structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  malformedInput : malformed c.a.q = true →
    FailEnvironment c p s (initial c.a (view p s))
  search : malformed c.a.q = false → FindEnvironment c p s
  duplicate : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q ≠ 0 →
    FailEnvironment c p s (preparedState c.a (view p s))
  create : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q = 0 →
    CreateEnvironment c p s
  reset : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q = 0 →
    StreamNew.slot c.a.q.stream = 0 → ResetEnvironment c p s (createdState c p s)
  resolve : malformed c.a.q = false → flag c.a.q ≠ 0 → lookup c.a.q ≠ 0 →
    IndexEnvironment c p s
  source : closing c.a.q → ∀ m, signaledState c p s (project c.a m) → FrameData c.a m
  finish : closing c.a.q → FinishEnvironment c p s (signaledState c p s)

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

abbrev Nested := Option MuxError.RISCV64.Report
abbrev Record := Machine × Machine × Nested
abbrev Report := List Record

def Piece (c : Call) (p : Mapping) (s u : Machine) (tr : Nested) : Stage → Prop
  | .code ev => tr = none ∧ Segment c.base c.caller s ev u
  | .find => tr = none ∧ FindRun c p s u
  | .create => tr = none ∧ CreateRun c p s u
  | .reset => tr = none ∧ ResetRun c p s u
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


end Libp2p.MplexFrame.RISCV64
