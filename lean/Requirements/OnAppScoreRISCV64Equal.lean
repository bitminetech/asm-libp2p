import Requirements.OnAppScoreRISCV64Plan

noncomputable section
namespace Libp2p.OnAppScore.RISCV64
set_option maxRecDepth 14000
set_option maxHeartbeats 6200000
open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open MplexHeader.RISCV64 (Outside physicalApart)
open VarintLength.RISCV64 (address_offset region_contains_offset applyPeerWrites applyPeerWrites_regs)
variable [placement : Placement] [peerPlacement : Peer.RISCV64.Placement]

def Entry (c : Call) (p : Mapping) (s : Machine) : Prop := Boundary c p s ∧ Loaded c p s

inductive Event
  | wrapper (i : Fin 17)
  | inner (event : Peer.RISCV64.Event)

def Event.exposed (c : Call) (p : Mapping) (s : Machine) : Event → Handle.RISCV64.Observation
  | .wrapper i => wrapperEvent c p s i
  | .inner e => e.exposed (child c p s)

def beforeCall : List (Fin 17) := [0,1,2,3,4,5]
def afterCall (c : Call) (p : Mapping) (s : Machine) : List (Fin 17) :=
  selection c p s ++ [13,14,15,16]

def trace (c : Call) (p : Mapping) (s : Machine) : List Event :=
  beforeCall.map Event.wrapper ++ ((Peer.RISCV64.trace (child c p s) p s).map Event.inner ++
    (afterCall c p s).map Event.wrapper)

inductive Step (c : Call) (p : Mapping) (original : Machine) : Event → Machine → Machine → Prop
  | wrapper {i : Fin 17} {s t : Machine}
      (before : s.regs.get? .PC ≠ some c.caller) (checked : fetchedStep c.base i s t)
      (observation : observed c.base i s = wrapperEvent c p original i) :
      Step c p original (.wrapper i) s t
  | inner {e : Peer.RISCV64.Event} {s t : Machine}
      (before : s.regs.get? .PC ≠ some c.caller)
      (checked : Peer.RISCV64.Step (child c p original) e s t) :
      Step c p original (.inner e) s t

inductive Retires (c : Call) (p : Mapping) (original : Machine) : List Event → Machine → Machine → Prop
  | done (s : Machine) (atCaller : s.regs.get? .PC = some c.caller) : Retires c p original [] s s
  | step : Step c p original event s t → Retires c p original rest t final → Retires c p original (event :: rest) s final

inductive ClosedExecution (c : Call) (p : Mapping) (original : Machine) : List Event → Machine → Machine → Prop
  | done (s : Machine) (atCaller : s.regs.get? .PC = some c.caller) : ClosedExecution c p original [] s s
  | step (single : ∀ writes : List PeerWrite, (∀ w ∈ writes, PeerSafe c p w.1) →
      Step c p original event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : ClosedExecution c p original es t u) : ClosedExecution c p original (event :: es) s u

inductive Interleaves (c : Call) (p : Mapping) (original : Machine) : Machine → List Event → List (List PeerWrite) → Machine → Prop
  | done (s : Machine) (atCaller : s.regs.get? .PC = some c.caller) (last : List PeerWrite)
      (allowed : ∀ w ∈ last, PeerSafe c p w.1) :
      Interleaves c p original s [] [last] (applyPeerWrites s last)
  | step (cpu : Step c p original event (applyPeerWrites s first) after)
      (allowed : ∀ w ∈ first, PeerSafe c p w.1)
      (rest : Interleaves c p original after es later t) :
      Interleaves c p original s (event :: es) (first :: later) t

def Run (c : Call) (p : Mapping) (s final : Machine) : Prop := Retires c p s (trace c p s) s final

abbrev AcrossEntries (claim : Call → Mapping → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def Result (c : Call) (p : Mapping) (s final : Machine) : Prop :=
  final.regs.get? .x10 = some 0#64 ∧
  (∃ tmp, Outside p s tmp [c.stack] ∧ final.mem = (writeScore c p s tmp).mem) ∧
  ∀ off bits, update c.geometry (c.header p s) ⟨c.handle p s,c.bits p s⟩ = some (off,bits) →
    off + 8 ≤ c.extent ∧ mappedBytes (p.view final) (c.node + BitVec.ofNat 64 off) 8 = bits

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ Result c p s final

def ABIClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.caller ∧
    final.regs.get? .x1 = some c.caller ∧ final.regs.get? .x2 = some c.sp ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ Result c p s final ∧ RAMFrame p.ordinary s final ∧
    ∀ e ∈ trace c p s, ∀ a width, (e.exposed c p s).data = some (a, width) →
      (width = 8 ∧ c.readable a) ∨ (width = 4 ∧ Span c.state a 4)

def TerminationClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.caller ∧
    ∀ t, Run c p s t → t = final

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List PeerWrite), slots.length = (trace c p s).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ serial, Run c p s serial ∧ Result c p s serial ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c p s s (trace c p s) slots final ∧ final.regs.get? .PC = some c.caller ∧
      final.regs.get? .x10 = some 0#64

def PublicTraceClaim : Prop := ∀ c p q s t, Entry c p s → Entry c q t →
  c.handle p s = c.handle q t →
  (Slot.Handle.index (c.handle p s) < c.geometry.count →
    c.header p s (c.geometry.start + Slot.Handle.index (c.handle p s) * Peer.stride) =
    c.header q t (c.geometry.start + Slot.Handle.index (c.handle q t) * Peer.stride)) →
  ∃ sf tf, Run c p s sf ∧ Run c q t tf ∧
    (trace c p s).map (Event.exposed c p s) = (trace c q t).map (Event.exposed c q t)

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ Result c p s final ∧ Stable p s final

def TimingClaim : Prop :=
  sites.all (fun site => Peer.RISCV64.timingSafe site.scalar) = true ∧ Peer.RISCV64.TimingClaim ∧
  AcrossEntries fun c p s => ∃ final, Run c p s final ∧ (trace c p s).length =
    12 + (if c.score p s = 0#64 then 0 else 5) + (Peer.RISCV64.trace (child c p s) p s).length

def EffectsClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.tags = s.tags ∧
    final.sailOutput = s.sailOutput ∧ final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

def requirements : Requirements where
  image := image.map (UInt8.ofNat ∘ BitVec.toNat)
  reference := ReferenceClaim
  abi := ABIClaim
  memorySafety := MemoryClaim
  termination := TerminationClaim
  concurrency := ConcurrencyClaim
  publicTrace := PublicTraceClaim
  disclosure := DisclosureClaim
  timing := TimingClaim
  effects := EffectsClaim

def PlacementClaim : Prop := ∀ a : Placement, ∀ b : Peer.RISCV64.Placement, Equal (@requirements a b)

end Libp2p.OnAppScore.RISCV64
