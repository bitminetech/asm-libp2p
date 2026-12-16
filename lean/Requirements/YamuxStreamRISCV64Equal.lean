import Models.YamuxStreamRISCV64Contract

noncomputable section
namespace Libp2p.YamuxStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def Safe (c : Call) : Prop :=
  Permitted c (firstPath c) ∧
  Permitted c (branchPath c) ∧
  Permitted c (checkPath c) ∧
  Permitted c (otherPath c) ∧
  Permitted c (resumeOtherPath c) ∧
  Permitted c (duplicatePath c) ∧
  Permitted c (parityPath c) ∧
  Permitted c (backlogPath c) ∧
  Permitted c (makePath c) ∧
  Permitted c (testNewPath c) ∧
  (StreamNew.slot c.q.stream ≠ 0 → Permitted c (ackPath c)) ∧
  Permitted c (resetPath c) ∧
  Permitted c (resumeResetPath c) ∧
  Permitted c (rejectPath c) ∧
  Permitted c (exitPath c)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .ITYPE (_,_,_,.ANDI) | .BTYPE (_,_,_,.BGEU) => true
  | _ => StreamNew.RISCV64.timingSafe i

inductive Record where
  | code (events : List Observation)
  | find (events : List MuxFind.RISCV64.Observation)
  | create (events : List StreamNew.RISCV64.Observation) (nested : List AllocSlot.RISCV64.Observation)
  | reset (events : List MuxRst.RISCV64.Observation)

def report (c : Call) : Block → Record
  | .code path => .code path
  | .find _ side => .find (MuxFind.RISCV64.publicTrace (c.base-848) c.state
      (c.frame+40) c.actions (query c.q side))
  | .create => .create (StreamNew.RISCV64.stages (createCall c)) (StreamNew.RISCV64.lookupTrace (createCall c))
  | .reset => .reset (MuxRst.RISCV64.trace (resetCall c))

def Record.cost : Record → Nat
  | .code es => es.length
  | .find es => es.length
  | .create es nested => es.length + nested.length
  | .reset es => es.length

def cost (c : Call) := ((route c).map (fun k => (report c k).cost)).sum

def Matches (c : Call) (p : Mapping) (s t : Machine) :=
  ∀ a : Address, (∀ x, c.scratch x → a ≠ p.physical x) →
    t.mem[a.toNat]? = (result c p s).mem[a.toNat]?

structure Public (c d : Call) : Prop where
  base : c.base = d.base
  state : c.state = d.state
  input : c.request = d.request
  output : c.actions = d.actions
  stack : c.stack = d.stack
  side : c.q.side = d.q.side
  result : lookup c.q c.q.side = lookup d.q d.q.side
  parity : peerID c.q = peerID d.q
  full : 256 ≤ c.q.backlog.toNat ↔ 256 ≤ d.q.backlog.toNat
  reset : c.q.resets = d.q.resets
  find : ∀ side, MuxFind.SameLayout (query c.q side) (query d.q side)
  layout : AllocSlot.SameLayout c.q.stream.table d.q.stream.table
  slot : StreamNew.slot c.q.stream = StreamNew.slot d.q.stream
  owner : conn c.q = conn d.q
  head : c.q.stream.head = d.q.stream.head

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t → Public c d →
  ∃ x y, Run c p s x ∧ Run d p t y ∧ (route c).map (report c) = (route d).map (report d)

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t, Run c p s t ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal MuxFind.RISCV64.requirements ∧
    Discv5.Baseline.Equal StreamNew.RISCV64.requirements ∧ Discv5.Baseline.Equal MuxRst.RISCV64.requirements)
def TerminationClaim : Prop :=
  Results (fun c p s t => cost c ≤ 1450 + 26*c.q.chain.length + 11*c.q.stream.table.heads.length ∧ ∀ u, Run c p s u → u = t)
def DisclosureClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def EffectsClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller ∧ Matches c p s t)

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
    MuxFind.RISCV64.requirements.timing ∧ StreamNew.RISCV64.requirements.timing ∧
    MuxRst.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.YamuxStream.RISCV64
