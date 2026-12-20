import Models.RpcSubRISCV64Loop
import Models.RpcSubRISCV64GatePath
import Models.RpcSubRISCV64Search
import Models.RpcSubRISCV64Choice
import Models.RpcSubRISCV64Comparison
import Models.RpcSubRISCV64Creation
import Models.RpcSubRISCV64Retire
import Models.RpcSubRISCV64Announce
import Models.RpcSubRISCV64Notify
import Requirements.RpcSubRISCV64Closing
import Models.RpcSubRISCV64Events
import Models.RpcSubRISCV64Decoder
noncomputable section

namespace Libp2p.RpcSub.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def NeedsSearch (q : Request) := ∃ f, fields q = some f ∧ ¬absent f

structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  parser : ScanEnvironment c p s
  digest : NeedsSearch c.a.q → DigestEnvironment c p s
  find : NeedsSearch c.a.q → FindEnvironment c p s
  notify : ∀ f i, selected c.a.q = some (f,i) → member c.a.q i &&& 1 ≠ f.subscribe → NotifyEnvironment c p s
  remove : ∀ f i, selected c.a.q = some (f,i) → member c.a.q i &&& 1 ≠ f.subscribe →
    PeerTopic.fits (notification c.a.q f) → f.subscribe = 0 → ¬offMesh c.a.q i → RemoveEnvironment c p s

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

abbrev Record := Machine × Machine
abbrev Report := List Record

def Piece (c : Call) (p : Mapping) (es : List Observation) (s u : Machine) : Stage → Prop
  | .code ev => Segment c.base c.caller s ev u
  | .parsePacket => Decoding c p (c.a.q.bytes.length+1) 0 s u es
  | .digest f => DigestRun c p (topic c.a.q f) s u
  | .find f => FindRun c p f s u
  | .notify f => NotifyRun c p f s u
  | .remove i => ∃ xs, LeaveRun c p i s u xs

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


end Libp2p.RpcSub.RISCV64
