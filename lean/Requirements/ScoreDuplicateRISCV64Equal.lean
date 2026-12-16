import Models.ScoreDuplicateRISCV64Contract

noncomputable section
namespace Libp2p.ScoreDuplicate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def Safe (c : Call) : Prop :=
  Permitted c (beginPath c) ∧
  Permitted c (readPath c) ∧
  Permitted c (checkPath c) ∧
  Permitted c (statusPath c) ∧
  Permitted c (windowPath c) ∧
  Permitted c (preparePath c) ∧
  Permitted c (deliverPath c) ∧
  Permitted c (resumePath c) ∧
  Permitted c (penaltyPath c) ∧
  Permitted c (invalidPath c) ∧
  Permitted c (skipPath c) ∧
  Permitted c (pendingPath c) ∧
  Permitted c (capacityPath c) ∧
  (c.q.entries.length < 12 → Permitted c (appendPath c)) ∧
  Permitted c (exitPath c)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .JAL (_, .Regidx 1) | .BTYPE (_,_,_,.BLTU) | .BTYPE (_,_,_,.BGEU) | .RTYPE (_,_,_,.SUB) => true
  | _ => ScoreInvalid.RISCV64.timingSafe i

def Record.cost : Record → Nat
  | .code es => es.length
  | .deliver es xs ys => es.length + xs.length + ys.length
  | .invalid es xs => es.length + xs.length

def Matches (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ a : Address, (∀ x, c.scratch x → a ≠ p.physical x) →
    t.mem[a.toNat]? = (result c p s).mem[a.toNat]?

structure Public (c d : Call) : Prop where
  base : c.base = d.base
  state : c.state = d.state
  input : c.request = d.request
  stack : c.stack = d.stack
  status : c.q.status = d.q.status
  duplicate : member c.q = member d.q
  length : c.q.entries.length = d.q.entries.length
  timely : c.q.now - c.q.validated ≤ c.q.window ↔ d.q.now - d.q.validated ≤ d.q.window
  seen : c.q.seen = d.q.seen
  start : c.q.start = d.q.start
  topic : c.q.topic = d.q.topic
  positive : accept c.q → delivery c.q = delivery d.q
  negative : penalize c.q → reject c.q = reject d.q

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t → Public c d →
  ∃ x y rs, Run c p s x rs ∧ Run d p t y rs

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t rs, Run c p s t rs ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ controls t = nextFlags c s ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧
    Discv5.Baseline.Equal ScoreDelivery.RISCV64.requirements ∧ Discv5.Baseline.Equal ScoreInvalid.RISCV64.requirements)
def TerminationClaim : Prop := ∀ c p s, Boundary c p s →
  ∃ t rs, Run c p s t rs ∧ (rs.map Record.cost).sum ≤
    1368 ∧
    ∀ u os, Run c p s u os → u = t ∧ os = rs
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ controls t = nextFlags c s ∧ Matches c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ controls t = nextFlags c s ∧ Matches c p s t)

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := MemoryClaim ∧ EffectsClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := sites.all (fun s => timingSafe s.scalar) = true ∧
    ScoreDelivery.RISCV64.requirements.timing ∧
    ScoreInvalid.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.ScoreDuplicate.RISCV64
