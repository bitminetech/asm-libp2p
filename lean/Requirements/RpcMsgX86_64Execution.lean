import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcMsgX86_64Loop
import Models.RpcMsgX86_64GatePath
import Models.RpcMsgX86_64Search
import Models.RpcMsgX86_64Decision
import Models.RpcMsgX86_64Rejection
import Models.RpcMsgX86_64Choice
import Models.RpcMsgX86_64Room
import Models.RpcMsgX86_64Release
import Models.RpcMsgX86_64Allocator
import Requirements.RpcMsgX86_64Closing
import Models.RpcMsgX86_64Events
import Models.RpcMsgX86_64Decoder

namespace Libp2p.RpcMsg.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


open Crypto.X86_64 (byteView)

def NeedsSearch (q : Request) := ∃ f, fields q = some f ∧ ¬absent f

structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  parser : ScanEnvironment rights c s
  digest : NeedsSearch c.a.q → DigestEnvironment c s
  find : NeedsSearch c.a.q → FindEnvironment rights c s
  penalty : ∀ f, selected c.a.q = some f → invalid c.a.q f → InvalidEnvironment rights c s
  allocation : ∀ f, selected c.a.q = some f → ¬invalid c.a.q f →
    free 0 c.a.q.heads ≠ none → fits c.a.q f → AllocEnvironment rights c s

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

abbrev Record := Cpu × Cpu
abbrev Report := List Record

def Piece (rights : Rights) (c : Call) (es : List Observation) (s u : Cpu) : Stage → Prop
  | .code ev => Segment rights c.base s ev u
  | .parsePacket => Decoding rights c (c.a.q.bytes.length+1) 0 s u es
  | .digest f => DigestRun c (topic c.a.q f) s u
  | .find f => FindRun rights c f s u
  | .penalty i => ∃ xs, InvalidRun rights c i s u xs
  | .alloc f => AllocRun rights c f s u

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


end Libp2p.RpcMsg.X86_64
