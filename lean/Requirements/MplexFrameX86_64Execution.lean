import Models.MplexFrameX86_64Route
import Models.MplexFrameX86_64Find
import Models.MplexFrameX86_64Create
import Models.MplexFrameX86_64Reset
import Models.MplexFrameX86_64Index
import Models.MplexFrameX86_64Finish
import Models.MplexFrameSource
import Models.MplexFrameX86_64Nested
import Models.MplexFrameX86_64Events
import Requirements.MplexFrameX86_64Closing
import Models.MplexFrameHistory
import Models.MplexFrameX86_64Sites
import UpstreamSHA.Proofs.X86_64.Memory64

namespace Libp2p.MplexFrame.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)




def effects (c : Call) : Effects (States c.a) :=
  ⟨writeState c.a,createState c,resetState c,finishState c,failState c⟩

def result (c : Call) (s : Cpu) :=
  reference (effects c) c.a.state c.a.q (initial c.a (byteView s.mem))

def createdState (c : Call) (s : Cpu) :=
  createState c c.a.q.stream (preparedState c.a (byteView s.mem))
def indexedState (c : Call) (s : Cpu) :=
  writeState c.a (preparedState c.a (byteView s.mem)) (c.a.connection+1464) (index c.a.q)
def signaledState (c : Call) (s : Cpu) :=
  writeState c.a (indexedState c s) (c.a.connection+1480) (signal c.a.q)

structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  malformedInput : malformed c.a.q = true →
    FailEnvironment rights c s (initial c.a (byteView s.mem))
  search : malformed c.a.q = false → FindEnvironment rights c s
  duplicate : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q ≠ 0 →
    FailEnvironment rights c s (preparedState c.a (byteView s.mem))
  create : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q = 0 →
    CreateEnvironment rights c s
  reset : malformed c.a.q = false → flag c.a.q = 0 → lookup c.a.q = 0 →
    StreamNew.slot c.a.q.stream = 0 → ResetEnvironment c s (createdState c s)
  resolve : malformed c.a.q = false → flag c.a.q ≠ 0 → lookup c.a.q ≠ 0 →
    IndexEnvironment c s
  source : closing c.a.q → ∀ m, signaledState c s (project c.a m) → FrameData c.a m
  finish : closing c.a.q → FinishEnvironment rights c s (signaledState c s)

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

abbrev Nested := Option MuxError.X86_64.Report
abbrev Record := Cpu × Cpu × Nested
abbrev Report := List Record

def Piece (rights : Rights) (c : Call) (s u : Cpu) (tr : Nested) : Stage → Prop
  | .code ev => tr = none ∧ Segment rights c.base s ev u
  | .find => tr = none ∧ FindRun rights c s u
  | .create => tr = none ∧ CreateRun rights c s u
  | .reset => tr = none ∧ ResetRun c s u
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


end Libp2p.MplexFrame.X86_64
