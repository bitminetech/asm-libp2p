import Models.RpcPartialARM64Loop
import Models.RpcPartialARM64GatePath
import Models.RpcPartialARM64Search
import Models.RpcPartialARM64DeliveryPath
import Models.RpcPartialARM64Space
import Models.RpcPartialARM64Reserve
import Models.RpcPartialARM64Output
import Requirements.RpcPartialARM64Closing
import Models.RpcPartialARM64Events
import Models.RpcPartialARM64Decoder

namespace Libp2p.RpcPartial.ARM64
open Arm64
open PeerRelease.ARM64 (Observation Access Contains)
open VarintLength.ARM64 (ambient)



def NeedsSearch (q : Request) := ¬off q ∧ ∃ f, fields q = some f ∧ ¬absent f

structure Environment (c : Call) (s : State) : Prop where
  parser : ¬off c.a.q → ScanEnvironment c s
  digest : NeedsSearch c.a.q → DigestEnvironment c s
  find : NeedsSearch c.a.q → FindEnvironment c s
  reserve : ∀ f, selected c.a.q = some f → ActionEnvironment c s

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

abbrev Record := State × State
abbrev Report := List Record

def Piece (c : Call) (es : List Observation) (s u : State) : Stage → Prop
  | .code ev => Segment c.base s ev u
  | .parsePacket => Decoding c (c.a.q.bytes.length+1) 0 s u es
  | .digest f => DigestRun c (topic c.a.q f) s u
  | .find f => FindRun c f s u
  | .reserve f => ActionRun c f s u

inductive Path (c : Call) (es : List Observation) : State → List Stage → Report → State → Prop
  | done (s) : Path c es s [] [] s
  | next {s t u k ks xs} : Piece c es s t k → Path c es t ks xs u →
    Path c es s (k :: ks) ((s,t) :: xs) u

def Execution (c : Call) (s : State) (es : List Observation) (xs : Report) (u : State) :=
  Path c es s (route c) xs u ∧ (off c.a.q → es = [])

def Entry (c : Call) (s : State) := Boundary c s ∧ Environment c s

def Value (c : Call) (s u : State) :=
  u.readReg64 .x0 = status c.a.q ∧
  ∀ x, c.a.data x → u.mem.read8 x = (reference Arm64.Memory.write64 Arm64.Memory.write8 c.a.actions c.a.retained c.a.q s.mem).read8 x

def Good (c : Call) (s u : State) :=
  Value c s u ∧ ABI s u ∧ Same c s u.mem


end Libp2p.RpcPartial.ARM64
