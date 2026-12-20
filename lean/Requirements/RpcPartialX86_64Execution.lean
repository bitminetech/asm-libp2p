import UpstreamSHA.Proofs.X86_64.Memory64
import Models.RpcPartialX86_64Loop
import Models.RpcPartialX86_64GatePath
import Models.RpcPartialX86_64Search
import Models.RpcPartialX86_64DeliveryPath
import Models.RpcPartialX86_64Space
import Models.RpcPartialX86_64Reserve
import Models.RpcPartialX86_64Output
import Requirements.RpcPartialX86_64Closing
import Models.RpcPartialX86_64Events
import Models.RpcPartialX86_64Decoder

namespace Libp2p.RpcPartial.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)


open Crypto.X86_64 (byteView)

def NeedsSearch (q : Request) := ¬off q ∧ ∃ f, fields q = some f ∧ ¬absent f

structure Environment (rights : Rights) (c : Call) (s : Cpu) : Prop where
  parser : ¬off c.a.q → ScanEnvironment rights c s
  digest : NeedsSearch c.a.q → DigestEnvironment c s
  find : NeedsSearch c.a.q → FindEnvironment rights c s
  reserve : ∀ f, selected c.a.q = some f → ActionEnvironment rights c s

inductive Stage where
  | code (events : List Observation)
  | parsePacket
  | digest (f : Fields)
  | find (f : Fields)
  | reserve (f : Fields)

def ignorePath (c : Call) : List Stage :=
  [.code (ignoreEvents c),.code (restoreEvents c)]

def reservePath (c : Call) (f : Fields) : List Stage :=
  [.code (reservationEvents c),.reserve f,.code (overflowEvents c)] ++
    if ShellEvent.Fits (action c.a.q f) then [.code (emitEvents c f),.code (restoreEvents c)]
    else [.code (shortEvents c)]

def searchPath (c : Call) (f : Fields) : List Stage :=
  [.code (packEvents c f),.digest f,.code (locateEvents c),.find f,.code (deliveryEvents c f)] ++
    if publish c.a.q f then reservePath c f else ignorePath c

def checkPath (c : Call) : List Stage :=
  match fields c.a.q with
  | none => ignorePath c
  | some f => .code (checkEvents c f) :: (if absent f then ignorePath c else searchPath c f)

def route (c : Call) : List Stage :=
  .code (gateEvents c) :: (if off c.a.q then ignorePath c else .parsePacket :: checkPath c)

abbrev Record := Cpu × Cpu
abbrev Report := List Record

def Piece (rights : Rights) (c : Call) (es : List Observation) (s u : Cpu) : Stage → Prop
  | .code ev => Segment rights c.base s ev u
  | .parsePacket => Decoding rights c (c.a.q.bytes.length+1) 0 s u es
  | .digest f => DigestRun c (topic c.a.q f) s u
  | .find f => FindRun rights c f s u
  | .reserve f => ActionRun rights c f s u

inductive Path (rights : Rights) (c : Call) (es : List Observation) : Cpu → List Stage → Report → Cpu → Prop
  | done (s) : Path rights c es s [] [] s
  | next {s t u k ks xs} : Piece rights c es s t k → Path rights c es t ks xs u →
    Path rights c es s (k :: ks) ((s,t) :: xs) u

def Execution (rights : Rights) (c : Call) (s : Cpu) (es : List Observation) (xs : Report) (u : Cpu) :=
  Path rights c es s (route c) xs u ∧ (off c.a.q → es = [])

def Entry (rights : Rights) (c : Call) (s : Cpu) := Boundary rights c s ∧ Environment rights c s

def Value (c : Call) (s u : Cpu) :=
  u.regs.rax = status c.a.q ∧
  ∀ x, c.a.data x → (byteView u.mem).read8 x = (reference Arm64.Memory.write64 Arm64.Memory.write8 c.a.actions c.a.retained c.a.q (byteView s.mem)).read8 x

def Good (c : Call) (s u : Cpu) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.RpcPartial.X86_64
