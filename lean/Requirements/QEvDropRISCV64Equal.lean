import Requirements.QEvDropRISCV64

namespace Libp2p.QEvDrop.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open VarintLength.RISCV64 (applyPeerWrites)

def Run (c : Call) (middle : List Copy.RISCV64.Event) (s t : Machine) : Prop :=
  middleTrace c middle ∧ Retires c (trace c middle) s t

def Event.pc : Event → Address
  | .inl o => o.pc
  | .inr e => e.1

def Event.accesses : Event → List Copy.RISCV64.DataAccess
  | .inl o => match o.data with
    | none => []
    | some (write, address, width) => [⟨address, width, write⟩]
  | .inr e => e.2

def ReferenceClaim : Prop := ∀ c p s, Entry c p s →
  ∃ middle t, Run c middle s t ∧ referenceMatch c p s t ∧
    accepts (remaining c.records c.accepted)

def ABIClaim : Prop := ∀ c p s, Entry c p s →
  ∃ middle t, Run c middle s t ∧ ABI c s t

def MemoryClaim : Prop := ∀ c p s, Entry c p s →
  ∃ middle t, Run c middle s t ∧
    (∀ e ∈ trace c middle, ∀ access ∈ e.accesses, accessAllowed c p access) ∧
    referenceMatch c p s t

def TerminationClaim : Prop := ∀ c p s, Entry c p s →
  ∃ middle t, Run c middle s t ∧ t.regs.get? .PC = some c.returnPC ∧
    (∀ e ∈ trace c middle, e.pc ≠ c.returnPC) ∧
    (∀ other events, Run c events s other → other = t) ∧
    (trace c middle).length ≤
      65 + 7 * c.records.length + 7 * byteCount (remaining c.records c.accepted)

def ConcurrencyClaim : Prop := ∀ c p s, Entry c p s →
  ∀ slots : List (List Peer),
    slots.length =
      (setupTrace c).length + (scanTrace c 0 c.records c.accepted).length +
        (prepareTrace c).length + (copySites c).length + (returnTrace c).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ middle t, Run c middle s t ∧ referenceMatch c p s t ∧
      Interleaves c s (trace c middle) slots (applyPeerWrites t slots.flatten)

def PublicTraceClaim : Prop := ∀ c d p q s t,
  Entry c p s → Entry d q t →
  c.base = d.base → c.events = d.events → c.input = d.input → c.stack = d.stack →
  c.accepted = d.accepted → c.records.map List.length = d.records.map List.length →
  ∃ cm dm cf df, Run c cm s cf ∧ Run d dm t df ∧
    (trace c cm).map Event.pc = (trace d dm).map Event.pc ∧
    (trace c cm).flatMap Event.accesses = (trace d dm).flatMap Event.accesses

def DisclosureClaim : Prop := ∀ c p s, Entry c p s →
  ∃ middle t, Run c middle s t ∧ referenceMatch c p s t ∧ Stable p s t

def timingSafe : instruction → Bool
  | .LOAD .. | .STORE .. | .RTYPE .. | .ITYPE .. | .BTYPE .. | .UTYPE ..
  | .JAL .. | .JALR .. => true
  | _ => false

def TimingClaim : Prop := sites.all (fun i => timingSafe i.scalar) = true ∧
  Copy.RISCV64.sites.all (fun i => Copy.RISCV64.timingSafe i.scalar) = true ∧ TerminationClaim

def EffectsClaim : Prop := ∀ c p s, Entry c p s →
  ∃ middle t, Run c middle s t ∧ Stable p s t ∧
    ∀ address, (∀ virtual, c.frame.Contains virtual → p.physical virtual ≠ address) →
      (∀ virtual, c.state.Contains virtual → p.physical virtual ≠ address) →
      t.mem.get? address.toNat = s.mem.get? address.toNat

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

end Libp2p.QEvDrop.RISCV64
