import Requirements.PeerRISCV64
import Requirements.SlotRISCV64Equal
import Proofs.Baseline

noncomputable section

namespace Libp2p.Peer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside)
open VarintLength.RISCV64 (applyPeerWrites patchByte)

variable [placement : Placement]

def Entry (c : Call) (p : Mapping) (s : Machine) : Prop := Boundary c p s ∧ Loaded c p s

inductive Event
  | wrapper (i : Fin 28)
  | leaf (observation : Slot.RISCV64.Observation)

def Event.exposed (c : Call) : Event → Observation
  | .wrapper i => wrapperEvent c i
  | .leaf e => ⟨e.pc, e.granules, e.data⟩

def beforeCall : List (Fin 28) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13]
def afterCall (c : Call) (p : Mapping) (s : Machine) : List (Fin 28) :=
  gateSites c p s ++ [22,23,24,25,26,27]

def leafTrace (c : Call) (p : Mapping) (s : Machine) : List Slot.RISCV64.Observation :=
  (Slot.RISCV64.path (leafCall c) p s).map (Slot.RISCV64.expectedEvent (leafCall c) p s)

def trace (c : Call) (p : Mapping) (s : Machine) : List Event :=
  (beforeCall.map Event.wrapper ++ (leafTrace c p s).map Event.leaf) ++
    (afterCall c p s).map Event.wrapper

inductive Step (c : Call) : Event → Machine → Machine → Prop
  | wrapper {i : Fin 28} {s t : Machine}
      (before : s.regs.get? .PC ≠ some c.caller) (checked : fetchedStep c.base i s t)
      (observation : observed c.base i s = wrapperEvent c i) : Step c (.wrapper i) s t
  | leaf {e : Slot.RISCV64.Observation} {s t : Machine}
      (before : s.regs.get? .PC ≠ some c.caller)
      (checked : Slot.RISCV64.Step (leafCall c).base (leafCall c).stop e s t) :
      Step c (.leaf e) s t

inductive Retires (c : Call) : List Event → Machine → Machine → Prop
  | done (s : Machine) (atCaller : s.regs.get? .PC = some c.caller) : Retires c [] s s
  | step : Step c event s t → Retires c rest t final → Retires c (event :: rest) s final

inductive ClosedExecution (c : Call) (p : Mapping) : List Event → Machine → Machine → Prop
  | done (s : Machine) (atCaller : s.regs.get? .PC = some c.caller) : ClosedExecution c p [] s s
  | step (single : ∀ writes : List Peer, (∀ w ∈ writes, PeerSafe c p w.1) →
      Step c event (applyPeerWrites s writes) (applyPeerWrites t writes))
      (rest : ClosedExecution c p es t u) : ClosedExecution c p (event :: es) s u

inductive Interleaves (c : Call) (p : Mapping) : Machine → List Event → List (List Peer) → Machine → Prop
  | done (s : Machine) (atCaller : s.regs.get? .PC = some c.caller) (last : List Peer)
      (allowed : ∀ w ∈ last, PeerSafe c p w.1) :
      Interleaves c p s [] [last] (applyPeerWrites s last)
  | step (cpu : Step c event (applyPeerWrites s first) after)
      (allowed : ∀ w ∈ first, PeerSafe c p w.1)
      (rest : Interleaves c p after es later t) :
      Interleaves c p s (event :: es) (first :: later) t

def Run (c : Call) (p : Mapping) (s final : Machine) : Prop := Retires c (trace c p s) s final

abbrev AcrossEntries (claim : Call → Mapping → Machine → Prop) :=
  ∀ c p s, Entry c p s → claim c p s

def ReferenceClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .x10 = some 0#64 ∧
    mappedBytes (p.view final) c.output 8 = result c p s ∧ Outside p s final [c.frame, c.out]

def ABIClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.caller ∧
    final.regs.get? .x1 = some c.caller ∧ final.regs.get? .x2 = some c.stack ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ Outside p s final [c.frame, c.out] ∧ RAMFrame p.ordinary s final ∧
    ∀ e ∈ trace c p s, ∀ a width, (e.exposed c).data = some (a, width) →
      (width = 8 ∧ (c.readable a ∨ c.frameWord a ∨ a = c.output)) ∨
        (width = 4 ∧ a = c.gateAddress ∧ c.raw ≠ 0 ∧ Span c.state a 4)

def TerminationClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.caller ∧
    ∀ t, Run c p s t → t = final

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List Peer), slots.length = (trace c p s).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ serial, Run c p s serial ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c p s (trace c p s) slots final ∧ final.regs.get? .PC = some c.caller ∧
      final.regs.get? .x10 = some 0#64 ∧ mappedBytes (p.view final) c.output 8 = result c p s

def PublicTraceClaim : Prop := ∀ c p q s t, Entry c p s → Entry c q t →
  (leafCall c).handle p s = (leafCall c).handle q t →
  (Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table →
    (leafCall c).header p s = (leafCall c).header q t) →
  ∃ sf tf, Run c p s sf ∧ Run c q t tf ∧ trace c p s = trace c q t

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .x10 = some 0#64 ∧ Stable p s final ∧
    mappedBytes (p.view final) c.output 8 = result c p s ∧ Outside p s final [c.frame, c.out]

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI) | .RTYPE (_, _, _, .ADD)
  | .BTYPE (_, _, _, .BEQ) | .UTYPE (_, _, .LUI) | .SHIFTIOP (_, _, _, .SLLI) | .JAL _ | .JALR _ => true
  | _ => false

def TimingClaim : Prop :=
  sites.all (fun site => timingSafe site.scalar) = true ∧
  Slot.RISCV64.sites.all (fun site => Slot.RISCV64.timingSafe site.scalar) = true ∧
  AcrossEntries fun c p s => ∃ final, Run c p s final ∧ (trace c p s).length =
      (22 + (if c.raw = 0#64 then 0 else if gateWord c p s = 1#64 then 5 else 6)) +
      (if Slot.low32 ((leafCall c).handle p s) < Slot.countWord (leafCall c).table then
        if Slot.low32 ((leafCall c).header p s) = Slot.high32 ((leafCall c).handle p s) then
          if Slot.high32 ((leafCall c).header p s) = 0 then 21 else 22
        else 19
      else 9)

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

def PlacementClaim : Prop := ∀ p : Placement, Equal (@requirements p)

end Libp2p.Peer.RISCV64
