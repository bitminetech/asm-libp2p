import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcSubX86_64Loop
import Models.RpcSubX86_64GatePath
import Models.RpcSubX86_64Search
import Models.RpcSubX86_64Choice
import Models.RpcSubX86_64Comparison
import Models.RpcSubX86_64Creation
import Models.RpcSubX86_64Retire
import Models.RpcSubX86_64Announce
import Models.RpcSubX86_64Notify
import Requirements.RpcSubX86_64Closing
import Models.RpcSubX86_64Events
import Models.RpcSubX86_64Decoder

namespace Libp2p.RpcSub.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


open Crypto.X86_64 (byteView)

def NeedsSearch (q : Request) := ∃ f, fields q = some f ∧ ¬absent f

structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  parser : ScanEnvironment rights c s
  digest : NeedsSearch c.a.q → DigestEnvironment c s
  find : NeedsSearch c.a.q → FindEnvironment rights c s
  notify : ∀ f i, selected c.a.q = some (f,i) → member c.a.q i &&& 1 ≠ f.subscribe → NotifyEnvironment rights c s
  remove : ∀ f i, selected c.a.q = some (f,i) → member c.a.q i &&& 1 ≠ f.subscribe →
    PeerTopic.fits (notification c.a.q f) → f.subscribe = 0 → ¬offMesh c.a.q i → RemoveEnvironment rights c s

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

abbrev Record := Cpu × Cpu
abbrev Report := List Record

def Piece (rights : Rights) (c : Call) (es : List Observation) (s u : Cpu) : Stage → Prop
  | .code ev => Segment rights c.base s ev u
  | .parsePacket => Decoding rights c (c.a.q.bytes.length+1) 0 s u es
  | .digest f => DigestRun c (topic c.a.q f) s u
  | .find f => FindRun rights c f s u
  | .notify f => NotifyRun rights c f s u
  | .remove i => ∃ xs, LeaveRun rights c i s u xs

inductive Path (rights : Rights) (c : Call) (es : List Observation) : Cpu → List Stage → Report → Cpu → Prop
  | done (s) : Path rights c es s [] [] s
  | next {s t u k ks xs} : Piece rights c es s t k → Path rights c es t ks xs u →
    Path rights c es s (k :: ks) ((s,t) :: xs) u

def Execution (rights : Rights) (c : Call) (s : Cpu) (es : List Observation) (xs : Report) (u : Cpu) :=
  Path rights c es s (route c) xs u

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = status c.a.q ∧
  ∀ x, c.a.data x → (byteView u.mem).read8 x = (reference .x86_64 Arm64.Memory.write64 Arm64.Memory.write8 c.a.state c.a.actions c.a.q (byteView s.mem)).read8 x

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.RpcSub.X86_64
