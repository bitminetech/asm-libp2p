import Requirements.FanoutClearTopicRISCV64

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (applyPeerWrites)

structure Initial (c : Call) (p : Mapping) (s : Machine) : Prop extends Entry c p s where
  saved : ∃ a b d f : Address, s.regs.get? .x9 = some a ∧ s.regs.get? .x18 = some b ∧
    s.regs.get? .x19 = some d ∧ s.regs.get? .x20 = some f
  ordinaryReads : ∀ a, c.readable a → ∀ j < 8, p.ordinary (p.physical (address a j))

def Run (c : Call) (s t : Machine) : Prop := Retires c.base (fullTrace c) s t

def Matches (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  t.regs.get? .x10 = some status ∧ mappedBytes (p.view t) c.request.countAddress 8 = 0 ∧
    OutsideMemory c p t (referenceMemory c p s c.request.peers)

def Restored (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.returnPC ∧ t.regs.get? .x9 = s.regs.get? .x9 ∧
  t.regs.get? .x18 = s.regs.get? .x18 ∧ t.regs.get? .x19 = s.regs.get? .x19 ∧
  t.regs.get? .x20 = s.regs.get? .x20 ∧ Stable p s t

abbrev Write := Address × BitVec 8

inductive Interleaves (c : Call) : Machine → List Observation → List (List Write) → Machine → Prop
  | done (s : Machine) (tail : List Write) : Interleaves c s [] [tail] (applyPeerWrites s tail)
  | cpu : Step c.base (applyPeerWrites s batch) t e → Interleaves c t events slots u →
      Interleaves c s (e :: events) (batch :: slots) u

def ReferenceClaim : Prop := ∀ c p s, Initial c p s → ∃ t, Run c s t ∧ Matches c p s t
def ABIClaim : Prop := ∀ c p s, Initial c p s → ∃ t, Run c s t ∧ Restored c p s t

def Access (c : Call) (p : Mapping) (w : Bool) (a : Address) (n : Nat) : Prop :=
  n = 8 ∧ (if w then c.writable a else c.readable a) ∧
    (∃ r ∈ [c.state,c.frame,c.arg], Span r a n) ∧
    ∀ j < n, p.ordinary (p.physical (address a j))

def MemoryClaim : Prop := ∀ c p s, Initial c p s → ∃ t, Run c s t ∧
  (∀ o ∈ fullTrace c, ∀ w a n, o.data = some (w,a,n) → Access c p w a n) ∧ Matches c p s t

def TerminationClaim : Prop := ∀ c p s, Initial c p s → ∃ t, Run c s t ∧
  t.regs.get? .PC = some c.returnPC ∧ (∀ o ∈ fullTrace c, o.pc ≠ c.returnPC) ∧
    (∀ u, Run c s u → u = t) ∧ (fullTrace c).length ≤ 21 + 31 * c.request.peers

def ConcurrencyClaim : Prop := ∀ c p s, Initial c p s →
  ∀ slots : List (List Write), slots.length = (fullTrace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ t, Run c s t ∧ Matches c p s t ∧ Interleaves c s (fullTrace c) slots (applyPeerWrites t slots.flatten)

def PublicAgreement (c d : Call) : Prop :=
  c.base = d.base ∧ c.stack = d.stack ∧ c.request.state = d.request.state ∧
    c.request.query = d.request.query ∧ c.request.peers = d.request.peers ∧
    c.request.countAddress = d.request.countAddress ∧
    ∀ n < c.request.peers, c.request.flagsAddress n = d.request.flagsAddress n ∧
      member (c.request.flags n) = member (d.request.flags n)

def PublicTraceClaim : Prop := ∀ c d p q s t, Initial c p s → Initial d q t → PublicAgreement c d →
  ∃ u v, Run c s u ∧ Run d t v ∧ fullTrace c = fullTrace d

def DisclosureClaim : Prop := ∀ c p s, Initial c p s → ∃ t, Run c s t ∧ Matches c p s t ∧ Stable p s t

def timingSafe : instruction → Bool
  | .LOAD .. | .STORE .. | .ITYPE (_,_,_,.ADDI) | .ITYPE (_,_,_,.ANDI) | .RTYPE (_,_,_,.ADD)
  | .BTYPE .. | .JAL .. | .JALR .. => true
  | _ => false

def TimingClaim : Prop := sites.all (fun i => timingSafe i.scalar) = true ∧
  PeerTopicAt.RISCV64.sites.all (fun i => PeerTopicAt.RISCV64.timingSafe i.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ c p s, Initial c p s → ∃ t, Run c s t ∧ Stable p s t ∧
  ∀ a, OutsideFrame c p a → (∀ b, c.state.Contains b → p.physical b ≠ a) →
    t.mem[a.toNat]? = s.mem[a.toNat]?

def requirements : Discv5.Baseline.Requirements where
  image := image.map UInt8.ofBitVec
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

end Libp2p.FanoutClearTopic.RISCV64
