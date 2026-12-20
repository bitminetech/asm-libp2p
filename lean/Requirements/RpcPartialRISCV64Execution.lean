import Models.RpcPartialRISCV64Loop
import Models.RpcPartialRISCV64GatePath
import Models.RpcPartialRISCV64Search
import Models.RpcPartialRISCV64DeliveryPath
import Models.RpcPartialRISCV64Space
import Models.RpcPartialRISCV64Reserve
import Models.RpcPartialRISCV64Output
import Requirements.RpcPartialRISCV64Closing
import Models.RpcPartialRISCV64Events
import Models.RpcPartialRISCV64Decoder
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM



def NeedsSearch (q : Request) := ¬off q ∧ ∃ f, fields q = some f ∧ ¬absent f

structure Environment (c : Call) (p : Mapping) (s : Machine) : Prop where
  parser : ¬off c.a.q → ScanEnvironment c p s
  digest : NeedsSearch c.a.q → DigestEnvironment c p s
  find : NeedsSearch c.a.q → FindEnvironment c p s
  reserve : ∀ f, selected c.a.q = some f → ActionEnvironment c p s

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

abbrev Record := Machine × Machine
abbrev Report := List Record

def Piece (c : Call) (p : Mapping) (es : List Observation) (s u : Machine) : Stage → Prop
  | .code ev => Segment c.base c.caller s ev u
  | .parsePacket => Decoding c p (c.a.q.bytes.length+1) 0 s u es
  | .digest f => DigestRun c p (topic c.a.q f) s u
  | .find f => FindRun c p f s u
  | .reserve f => ActionRun c p f s u

inductive Path (c : Call) (p : Mapping) (es : List Observation) : Machine → List Stage → Report → Machine → Prop
  | done (s) : Path c p es s [] [] s
  | next {s t u k ks xs} : Piece c p es s t k → Path c p es t ks xs u →
    Path c p es s (k :: ks) ((s,t) :: xs) u

def Execution (c : Call) (p : Mapping) (s : Machine) (es : List Observation) (xs : Report) (u : Machine) :=
  Path c p es s (route c) xs u ∧ (off c.a.q → es = [])

def Entry (c : Call) (p : Mapping) (s : Machine) := Boundary c p s ∧ Environment c p s

def Value (c : Call) (p : Mapping) (s u : Machine) :=
  u.regs.get? .x10 = some (status c.a.q) ∧
  ∀ x, c.a.data x → (view p u).read8 x = (reference Arm64.Memory.write64 Arm64.Memory.write8 c.a.actions c.a.retained c.a.q (view p s)).read8 x

def Good (c : Call) (p : Mapping) (s u : Machine) :=
  Value c p s u ∧ ABI c p s u ∧ Same c p s u


end Libp2p.RpcPartial.RISCV64
