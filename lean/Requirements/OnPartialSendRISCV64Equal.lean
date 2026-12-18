import Models.OnPartialSendRISCV64Contract

noncomputable section
namespace Libp2p.OnPartialSend.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord)

def Footprint (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  ∀ a : Address, (∀ x, c.owned x → a ≠ p.physical x) → t.mem[a.toNat]? = s.mem[a.toNat]?

def Permitted (c : Call) (os : List Observation) :=
  ∀ o ∈ os, ∀ a n, o.data = some (a,n) → c.allowed a n
def Safe (c : Call) : Prop :=
  Permitted c (startPath c) ∧
  Permitted c (lookupPath c) ∧
  (index c.q < c.q.peers.count → Permitted c (checkPath c)) ∧
  (index c.q < c.q.peers.count → Permitted c (flagsPath c)) ∧
  Permitted c (cachePath c) ∧
  Permitted c (findPath c) ∧
  Permitted c (inspectPath c) ∧
  (connected c.q → found c.q → Permitted c (subscriptionPath c)) ∧
  Permitted c (fullPath c) ∧
  Permitted c (metadataPath c) ∧
  Permitted c (shortPath c) ∧
  Permitted c (sendPath c) ∧
  Permitted c (exitPath c)

def timingSafe (i : instruction) : Bool :=
  match i with
  | .MUL _ | .ITYPE (_,_,_,.ANDI) | .BTYPE (_,_,_,.BGEU) => true
  | _ => GSSendPartial.RISCV64.timingSafe i

def Record.cost : Record → Nat
  | .code es => es.length
  | .find es => es.length
  | .transmit es => es.length

structure Public (c d : Call) : Prop where
  base : c.base = d.base
  state : c.state = d.state
  input : c.request = d.request
  stack : c.stack = d.stack
  range : index c.q < c.q.peers.count ↔ index d.q < d.q.peers.count
  address : peerAddr c.state c.q = peerAddr d.state d.q
  status : connected c.q ↔ connected d.q
  lookup : TopicFind.SameLayout c.q.key d.q.key
  matchTopic : found c.q ↔ found d.q
  enable : c.q.enabled = 0 ↔ d.q.enabled = 0
  capability : negotiated c.q ↔ negotiated d.q
  nonempty : msg c.q = 0 ↔ msg d.q = 0
  requests : wants c.q ↔ wants d.q
  optional : metaLen c.q = 0 ↔ metaLen d.q = 0
  slot : topicAddr c.state c.q = topicAddr d.state d.q
  payload : c.payload = d.payload
  request : ∀ f, selection c.q = some f → packet c.q f = packet d.q f

def PublicTraceClaim : Prop := ∀ c d p s t, Boundary c p s → Boundary d p t → Public c d →
  ∃ x y rs, Run c p s x rs ∧ Run d p t y rs

def Results (post : Call → Mapping → Machine → Machine → Prop) : Prop :=
  ∀ c p s, Boundary c p s →
    ∃ t rs, Run c p s t rs ∧ post c p s t

def ReferenceClaim : Prop :=
  Results (fun c p s t => t.regs.get? .x10 = some 0#64 ∧ Matches c p s t)
def ABIClaim : Prop :=
  Results (fun c p s t => Stable p s t ∧ t.regs.get? .PC = some c.caller ∧ t.regs.get? .x2 = some c.stack ∧ t.regs.get? .x1 = some c.caller)
def MemoryClaim : Prop :=
  Results (fun c p s t => Footprint c p s t ∧ Safe c ∧ Discv5.Baseline.Equal TopicFind.RISCV64.requirements ∧
    Discv5.Baseline.Equal GSSendPartial.RISCV64.requirements)
def TerminationClaim : Prop := ∀ c p s, Boundary c p s →
  ∃ t rs, Run c p s t rs ∧ (rs.map Record.cost).sum ≤
    9064 + (8 * c.q.key.count + 11) * c.q.key.entries.length + 15 +
      8 * ((GSSendPartial.payload (packet c.q true)).length + (GSSendPartial.payload (packet c.q false)).length) ∧
    ∀ u os, Run c p s u os → u = t ∧ os = rs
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
    TopicFind.RISCV64.requirements.timing ∧ GSSendPartial.RISCV64.requirements.timing ∧ PublicTraceClaim
  effects := EffectsClaim

end Libp2p.OnPartialSend.RISCV64
