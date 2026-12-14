import Requirements.AppStreamRISCV64
import Requirements.SlotRISCV64Equal
import Proofs.Baseline

noncomputable section

namespace Libp2p.AppStream.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine Observation)
open MplexHeader.RISCV64 (Outside)
open VarintLength.RISCV64 (applyPeerWrites patchByte)

variable [placement : Placement] [inner : Stream.RISCV64.Placement]

def Entry (c : Call) (p : Mapping) (s : Machine) : Prop := Boundary c p s ∧ Loaded c p s

inductive Event
  | wrapper (i : Fin 23) (slot : Nat)
  | stream (event : Stream.RISCV64.Event)

def Event.exposed (c : Call) : Event → Observation
  | .wrapper i slot => wrapperEvent c slot i
  | .stream e => e.exposed c.streamCall

def trace (c : Call) (p : Mapping) (s : Machine) : List Event :=
  let slot := c.live p s
  prefixPath.map (fun i => .wrapper i slot) ++
    ((Stream.RISCV64.trace c.streamCall p s).map Event.stream ++
      (suffixPath c p s).map (fun i => .wrapper i slot))

inductive Step (c : Call) : Event → Machine → Machine → Prop
  | wrapper {i : Fin 23} {slot : Nat} {s t : Machine}
      (before : s.regs.get? .PC ≠ some c.caller) (checked : fetchedStep c.base i s t)
      (observation : observed c.base i s = wrapperEvent c slot i) : Step c (.wrapper i slot) s t
  | stream {e : Stream.RISCV64.Event} {s t : Machine}
      (before : s.regs.get? .PC ≠ some c.caller)
      (checked : Stream.RISCV64.Step c.streamCall e s t) : Step c (.stream e) s t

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
    mappedBytes (p.view final) c.output 8 = c.result p s ∧ Outside p s final [c.wholeFrame, c.out]

def ABIClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.caller ∧
    final.regs.get? .x1 = some c.caller ∧ final.regs.get? .x2 = some c.stack ∧
    ∀ r, volatile r = false → final.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ Outside p s final [c.wholeFrame, c.out] ∧ RAMFrame p.ordinary s final ∧
    ∀ e ∈ trace c p s, ∀ a width, (e.exposed c).data = some (a, width) →
      width = 8 ∧ (c.readable a ∨ c.frameWord a ∨ a = c.output)

def TerminationClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .PC = some c.caller ∧
    ∀ t, Run c p s t → t = final

def ConcurrencyClaim : Prop := AcrossEntries fun c p s =>
  ∀ slots : List (List Peer), slots.length = (trace c p s).length + 1 →
    (∀ w ∈ slots.flatten, PeerSafe c p w.1) →
    ∃ serial, Run c p s serial ∧
      let final := applyPeerWrites serial slots.flatten
      Interleaves c p s (trace c p s) slots final ∧ final.regs.get? .PC = some c.caller ∧
      final.regs.get? .x10 = some 0#64 ∧ mappedBytes (p.view final) c.output 8 = c.result p s

def PublicTraceClaim : Prop := ∀ c p q s t, Entry c p s → Entry c q t →
  c.handle p s = c.handle q t →
  (∀ off, off + 8 ≤ c.extent → off % 8 = 0 → c.wordAt p s off = c.wordAt q t off) →
  ∃ sf tf, Run c p s sf ∧ Run c q t tf ∧ trace c p s = trace c q t

def DisclosureClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.regs.get? .x10 = some 0#64 ∧ Stable p s final ∧
    mappedBytes (p.view final) c.output 8 = c.result p s ∧ Outside p s final [c.wholeFrame, c.out]

def timingSafe : instruction → Bool
  | .LOAD _ | .STORE _ | .ITYPE (_, _, _, .ADDI) | .ITYPE (_, _, _, .ANDI)
  | .RTYPE (_, _, _, .ADD) | .BTYPE (_, _, _, .BEQ) | .BTYPE (_, _, _, .BNE)
  | .JAL _ | .JALR _ => true
  | _ => false

def TimingClaim : Prop :=
  sites.all (fun site => timingSafe site.scalar) = true ∧
  Stream.RISCV64.sites.all (fun site => Stream.RISCV64.timingSafe site.scalar) = true ∧
  Slot.RISCV64.sites.all (fun site => Slot.RISCV64.timingSafe site.scalar) = true ∧
  AcrossEntries fun c p s => ∃ final, Run c p s final ∧
    (trace c p s).length = 6 + (Stream.RISCV64.trace c.streamCall p s).length +
      (if c.live p s = 0 then 9 else
        if c.wordAt p s (c.live p s + kindField) ≠ applicationKind then 14 else
          if reported (c.wordAt p s (c.live p s + flagsField)) then 16 else 17)

def EffectsClaim : Prop := AcrossEntries fun c p s =>
  ∃ final, Run c p s final ∧ final.tags = s.tags ∧
    final.sailOutput = s.sailOutput ∧ final.cycleCount = s.cycleCount ∧ final.choiceState = s.choiceState

def placedRequirements : Requirements where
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

def PlacementClaim : Prop := ∀ (p : Placement) (inner : Stream.RISCV64.Placement), Equal (@placedRequirements p inner)

abbrev fixedPlacement : Placement := ⟨-26224, by decide +kernel⟩
abbrev fixedStream : Stream.RISCV64.Placement := ⟨-128, by decide +kernel⟩

def requirements := @placedRequirements fixedPlacement fixedStream

end Libp2p.AppStream.RISCV64
