import Models.RpcSubARM64Loop
import Models.RpcSubARM64GatePath
import Models.RpcSubARM64Search
import Models.RpcSubARM64Choice
import Models.RpcSubARM64Comparison
import Models.RpcSubARM64Creation
import Models.RpcSubARM64Retire
import Models.RpcSubARM64Announce
import Models.RpcSubARM64Notify
import Requirements.RpcSubARM64Closing
import Models.RpcSubARM64Events
import Models.RpcSubARM64Decoder

namespace Libp2p.RpcSub.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def NeedsSearch (q : Request) := ∃ f, fields q = some f ∧ ¬absent f

structure Environment (c : Call) (s : State) : Prop where
  parser : ScanEnvironment c s
  digest : NeedsSearch c.a.q → DigestEnvironment c s
  find : NeedsSearch c.a.q → FindEnvironment c s
  notify : ∀ f i, selected c.a.q = some (f,i) → member c.a.q i &&& 1 ≠ f.subscribe → NotifyEnvironment c s
  remove : ∀ f i, selected c.a.q = some (f,i) → member c.a.q i &&& 1 ≠ f.subscribe →
    PeerTopic.fits (notification c.a.q f) → f.subscribe = 0 → ¬offMesh c.a.q i → RemoveEnvironment c s

inductive Stage where
  | code (events : List Observation)
  | parsePacket
  | digest (f : Fields)
  | find (f : Fields)
  | notify (f : Fields)
  | remove (i : Nat)

def ignorePath (c : Call) : List Stage := [.code (restoreEvents c)]

def tidyPath (c : Call) (i : Nat) : List Stage := .code (tidyEvents c i) :: ignorePath c

def departPath (c : Call) (i : Nat) : List Stage :=
  .code (meshEvents c i) :: (if offMesh c.a.q i then tidyPath c i else
    .code (removeEvents c) :: .remove i :: tidyPath c i)

def notifyPath (c : Call) (f : Fields) (i : Nat) : List Stage :=
  .code (prepareNote c) :: .notify f :: .code (overflowEvents c) ::
    (if PeerTopic.fits (notification c.a.q f) then .code (classifyEvents c) ::
      (if f.subscribe = 0 then departPath c i else .code (joinEvents c f i) :: ignorePath c)
    else [.code (shortEvents c)])

def comparePath (c : Call) (f : Fields) (i : Nat) : List Stage :=
  .code (compareEvents c f i) ::
    (if member c.a.q i &&& 1 = f.subscribe then
      (if f.subscribe = 0 then ignorePath c else .code (refreshEventsAt c i) :: ignorePath c)
    else notifyPath c f i)

def searchPath (c : Call) (f : Fields) : List Stage :=
  .code (packEvents c f) :: .digest f :: .code (locateEvents c) :: .find f :: .code (choiceEvents c f) ::
    (match choose c.a.q f with
    | none => ignorePath c
    | some i => comparePath c f i)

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
  | .notify f => NotifyRun c f s u
  | .remove i => ∃ xs, LeaveRun c i s u xs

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


end Libp2p.RpcSub.ARM64
