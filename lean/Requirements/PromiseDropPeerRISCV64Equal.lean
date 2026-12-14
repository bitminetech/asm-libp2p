import Requirements.PromiseDropPeerRISCV64

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (applyPeerWrites)

def Run (c : Call) (s t : Machine) := Retires c.base (fullTrace c) s t

def Matches (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  t.regs.get? .x10 = some status ∧ t.mem = (sweep c p c.table capacity s).mem ∧
  ∀ a, c.writable a → mappedBytes (p.view t) a 8 = afterDeparture c.key (c.original a)

def Restored (c : Call) (p : Mapping) (s t : Machine) : Prop :=
  t.regs.get? .PC = some c.returnPC ∧ t.regs.get? .x2 = some c.stack ∧
  t.regs.get? .x1 = some c.returnPC ∧ Stable p s t

abbrev Write := Address × BitVec 8

inductive Interleaves (c : Call) : Machine → List Observation → List (List Write) → Machine → Prop
  | done (s : Machine) (tail : List Write) : Interleaves c s [] [tail] (applyPeerWrites s tail)
  | cpu : Step c.base (applyPeerWrites s batch) t e → Interleaves c t events slots u →
      Interleaves c s (e :: events) (batch :: slots) u

def ReferenceClaim : Prop := ∀ c p s, Entry c p s → ∃ t, Run c s t ∧ Matches c p s t
def ABIClaim : Prop := ∀ c p s, Entry c p s → ∃ t, Run c s t ∧ Restored c p s t

def Access (c : Call) (p : Mapping) (w : Bool) (a : Address) (n : Nat) : Prop :=
  n = 8 ∧ (if w then c.writable a else c.readable a) ∧
    (∃ r ∈ [c.state,c.arg], Span r a n) ∧
    ∀ j < n, p.ordinary (p.physical (address a j))

def MemoryClaim : Prop := ∀ c p s, Entry c p s → ∃ t, Run c s t ∧
  (∀ o ∈ fullTrace c, ∀ w a n, o.data = some (w,a,n) → Access c p w a n) ∧ Matches c p s t

def TerminationClaim : Prop := ∀ c p s, Entry c p s → ∃ t, Run c s t ∧
  t.regs.get? .PC = some c.returnPC ∧ (∀ o ∈ fullTrace c, o.pc ≠ c.returnPC) ∧
    (∀ u, Run c s u → u = t) ∧ (fullTrace c).length ≤ 7 * capacity + 6

def ConcurrencyClaim : Prop := ∀ c p s, Entry c p s →
  ∀ slots : List (List Write), slots.length = (fullTrace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ t, Run c s t ∧ Matches c p s t ∧ Interleaves c s (fullTrace c) slots (applyPeerWrites t slots.flatten)

def PublicAgreement (c d : Call) : Prop :=
  c.base = d.base ∧ c.stack = d.stack ∧ c.stateBase = d.stateBase ∧
  c.query = d.query ∧ c.offset = d.offset ∧ c.returnPC = d.returnPC ∧
  ∀ i < capacity, c.original (record c.table i) = c.key ↔ d.original (record d.table i) = d.key

def PublicTraceClaim : Prop := ∀ c d p q s t, Entry c p s → Entry d q t → PublicAgreement c d →
  ∃ u v, Run c s u ∧ Run d t v ∧ fullTrace c = fullTrace d

def DisclosureClaim : Prop := ∀ c p s, Entry c p s → ∃ t, Run c s t ∧ Matches c p s t ∧ Stable p s t

def timingSafe : instruction → Bool
  | .LOAD .. | .STORE .. | .ITYPE (_,_,_,.ADDI) | .ITYPE (_,_,_,.ANDI) | .RTYPE (_,_,_,.ADD)
  | .BTYPE .. | .JAL .. | .JALR .. => true
  | _ => false

def TimingClaim : Prop := sites.all (fun i => timingSafe i.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ c p s, Entry c p s → ∃ t, Run c s t ∧ Stable p s t ∧
  ∀ a, (∀ b, c.state.Contains b → p.physical b ≠ a) →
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

end Libp2p.PromiseDropPeer.RISCV64
