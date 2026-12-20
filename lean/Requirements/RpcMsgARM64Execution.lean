import Models.RpcMsgARM64Loop
import Models.RpcMsgARM64GatePath
import Models.RpcMsgARM64Search
import Models.RpcMsgARM64Decision
import Models.RpcMsgARM64Rejection
import Models.RpcMsgARM64Choice
import Models.RpcMsgARM64Room
import Models.RpcMsgARM64Release
import Models.RpcMsgARM64Allocator
import Requirements.RpcMsgARM64Closing
import Models.RpcMsgARM64Events
import Models.RpcMsgARM64Decoder

namespace Libp2p.RpcMsg.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def NeedsSearch (q : Request) := ∃ f, fields q = some f ∧ ¬absent f

structure Environment (c : Call) (s : State) : Prop where
  parser : ScanEnvironment c s
  digest : NeedsSearch c.a.q → DigestEnvironment c s
  find : NeedsSearch c.a.q → FindEnvironment c s
  penalty : ∀ f, selected c.a.q = some f → invalid c.a.q f → InvalidEnvironment c s
  allocation : ∀ f, selected c.a.q = some f → ¬invalid c.a.q f →
    free 0 c.a.q.heads ≠ none → fits c.a.q f → AllocEnvironment c s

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

abbrev Record := State × State
abbrev Report := List Record

def Piece (c : Call) (es : List Observation) (s u : State) : Stage → Prop
  | .code ev => Segment c.base s ev u
  | .parsePacket => Decoding c (c.a.q.bytes.length+1) 0 s u es
  | .digest f => DigestRun c (topic c.a.q f) s u
  | .find f => FindRun c f s u
  | .penalty i => ∃ xs, InvalidRun c i s u xs
  | .alloc f => AllocRun c f s u

inductive Path (c : Call) (es : List Observation) : State → List Stage → Report → State → Prop
  | done (s) : Path c es s [] [] s
  | next {s t u k ks xs} : Piece c es s t k → Path c es t ks xs u →
    Path c es s (k :: ks) ((s,t) :: xs) u

def Execution (c : Call) (s : State) (es : List Observation) (xs : Report) (u : State) :=
  Path c es s (route c) xs u

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = status c.a.q ∧
  ∀ x, c.a.data x → u.mem.read8 x = (reference .arm64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q s.mem).read8 x

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.RpcMsg.ARM64
