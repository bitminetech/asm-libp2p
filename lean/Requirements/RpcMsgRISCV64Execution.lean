import Models.RpcMsgRISCV64Loop
import Models.RpcMsgRISCV64GatePath
import Models.RpcMsgRISCV64Search
import Models.RpcMsgRISCV64Decision
import Models.RpcMsgRISCV64Rejection
import Models.RpcMsgRISCV64Choice
import Models.RpcMsgRISCV64Room
import Models.RpcMsgRISCV64Release
import Models.RpcMsgRISCV64Allocator
import Requirements.RpcMsgRISCV64Closing
import Models.RpcMsgRISCV64Events
import Models.RpcMsgRISCV64Decoder
noncomputable section

namespace Libp2p.RpcMsg.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def NeedsSearch (q : Request) := ∃ f, fields q = some f ∧ ¬absent f

structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  parser : ScanEnvironment c p s
  digest : NeedsSearch c.a.q → DigestEnvironment c p s
  find : NeedsSearch c.a.q → FindEnvironment c p s
  penalty : ∀ f, selected c.a.q = some f → invalid c.a.q f → InvalidEnvironment c p s
  allocation : ∀ f, selected c.a.q = some f → ¬invalid c.a.q f →
    free 0 c.a.q.heads ≠ none → fits c.a.q f → AllocEnvironment c p s

inductive Stage where
  | code (events : List Observation)
  | parsePacket
  | digest (f : Fields)
  | find (f : Fields)
  | penalty (i : Nat)
  | alloc (f : Fields)

def ignorePath (c : Call) : List Stage := [.code (restoreEvents c)]

def sendPath (c : Call) (f : Fields) (j : Nat) : List Stage :=
  .alloc f :: .code (readOffEvents c ++ exhaustedEvents c) ::
    (if heapResult (messageHeap c.a.q f) = 0 then ignorePath c else
      .code (payloadEvents c f) :: .code (pendingEvents c j) :: .code (deliveryEvents c f) :: ignorePath c)

def reservePath (c : Call) (f : Fields) (j : Nat) : List Stage :=
  .code (roomEvents c f) :: (if fits c.a.q f then sendPath c f j else [.code (shortEvents c)])

def validPath (c : Call) (f : Fields) : List Stage :=
  .code (choiceEvents c) ::
    (match free 0 c.a.q.heads with
    | none => ignorePath c
    | some (j,_) => reservePath c f j)

def selectedPath (c : Call) (f : Fields) : List Stage :=
  .code (inspectSigningEvents c f) ::
    (if invalid c.a.q f then .code (rejectEvents c) :: .penalty (index c.a.q f).toNat ::
      .code (rejectedEvents c) :: ignorePath c else validPath c f)

def searchPath (c : Call) (f : Fields) : List Stage :=
  .code (packEvents c f) :: .digest f :: .code (locateEvents c) :: .find f :: .code (decisionEvents c f) ::
    (if index c.a.q f = -1 then ignorePath c else
      if c.a.q.topicFlags (index c.a.q f).toNat &&& 1 = 0 then ignorePath c else selectedPath c f)

def checkPath (c : Call) : List Stage :=
  match fields c.a.q with
  | none => ignorePath c
  | some f => .code (checkEvents c f) :: (if absent f then ignorePath c else searchPath c f)

def route (c : Call) : List Stage :=
  .code (gateEvents c) :: .parsePacket :: checkPath c

abbrev Record := Machine × Machine
abbrev Report := List Record

def Piece (c : Call) (p : Mapping) (es : List Observation) (s u : Machine) : Stage → Prop
  | .code ev => Segment c.base c.caller s ev u
  | .parsePacket => Decoding c p (c.a.q.bytes.length+1) 0 s u es
  | .digest f => DigestRun c p (topic c.a.q f) s u
  | .find f => FindRun c p f s u
  | .penalty i => ∃ xs, InvalidRun c p i s u xs
  | .alloc f => AllocRun c p f s u

inductive Path (c : Call) (p : Mapping) (es : List Observation) : Machine → List Stage → Report → Machine → Prop
  | done (s) : Path c p es s [] [] s
  | next {s t u k ks xs} : Piece c p es s t k → Path c p es t ks xs u →
    Path c p es s (k :: ks) ((s,t) :: xs) u

def Execution (c : Call) (p : Mapping) (s : Machine) (es : List Observation) (xs : Report) (u : Machine) :=
  Path c p es s (route c) xs u

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some (status c.a.q) ∧
  ∀ x, c.a.data x → (view p u).read8 x = (reference .riscv64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (view p s)).read8 x

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u


end Libp2p.RpcMsg.RISCV64
