import Reference.MplexHeader
import Proofs.MplexHeaderRISCV64Execution

namespace Libp2p.MplexHeader.RISCV64

variable [placement : CallPlacement]

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (Machine)
open Libp2p.VarintPut.RISCV64 (applyPeerWrites)

def callTrace (p : Placement) (s : Machine) (base input : Address) : Trace :=
  publicTrace base (mappedBytes (p.view s) input 8) (mappedBytes (p.view s) (input + 8#64) 8)

def OutputMatches (p : Placement) (s u : Machine) (input out : Address) : Prop :=
  MplexHeader.Output (p.view u).byteAt out (UInt64.ofBitVec (mappedBytes (p.view s) input 8))
    (UInt64.ofBitVec (mappedBytes (p.view s) (input + 8#64) 8))

abbrev AcrossEntries (claim : Placement → Machine → Address → Address → Address →
    Address → Address → Prop) : Prop :=
  ∀ p s base input out sp link, Entry p s base input out sp link → claim p s base input out sp link

def ReferenceClaim : Prop := MplexHeader.WireClaim ∧ AcrossEntries fun p s base input out _ _ =>
  ∃ u, Invocation p base s (callTrace p s base input) u ∧
    u.regs.get? .x10 = some 0#64 ∧ OutputMatches p s u input out

def ABIClaim : Prop := AcrossEntries fun p s base input _ sp link =>
  ∃ u, Invocation p base s (callTrace p s base input) u ∧
    u.regs.get? .PC = some link ∧ u.regs.get? .x1 = some link ∧ u.regs.get? .x2 = some sp ∧
    ∀ r, mutable r = false → u.regs.get? r = s.regs.get? r

def MemoryClaim : Prop := AcrossEntries fun p s base input out sp _ =>
  ∃ u, Invocation p base s (callTrace p s base input) u ∧
    RAMFrame p.ordinary s u ∧ Outside p s u [stackRegion sp, outputRegion out]

def TerminationClaim : Prop := AcrossEntries fun p s base input out sp link =>
  ∃ u, ScheduledFirstReturn p base input out sp link s (callTrace p s base input) u ∧
    (callTrace p s base input).length ≤ 147 ∧ u.regs.get? .PC = some link

def ConcurrencyClaim : Prop := AcrossEntries fun p s base input out sp link =>
  ∀ slots : List (List Peer), slots.length = (callTrace p s base input).length →
    SafeWrites p base input out sp slots.flatten →
    ∃ u, ScheduledFirstReturn p base input out sp link s (callTrace p s base input) u ∧
      Stable p s u ∧ u.regs.get? .PC = some link ∧ u.regs.get? .x1 = some link ∧
      u.regs.get? .x2 = some sp ∧ u.regs.get? .x10 = some 0#64 ∧ OutputMatches p s u input out ∧
      Outside p (applyPeerWrites s slots.flatten) u [stackRegion sp, outputRegion out]

def PublicTraceClaim : Prop := ∀ p q s t base input out sp link,
  Entry p s base input out sp link → Entry q t base input out sp link →
  mappedBytes (p.view s) input 8 = mappedBytes (q.view t) input 8 →
  mappedBytes (p.view s) (input + 8#64) 8 = mappedBytes (q.view t) (input + 8#64) 8 →
  ∃ u v, Invocation p base s (callTrace p s base input) u ∧
    Invocation q base t (callTrace q t base input) v ∧ callTrace p s base input = callTrace q t base input

def DisclosureClaim : Prop := AcrossEntries fun p s base input out sp _ =>
  ∃ u, Invocation p base s (callTrace p s base input) u ∧ u.regs.get? .x10 = some 0#64 ∧
    OutputMatches p s u input out ∧ Stable p s u ∧ Outside p s u [stackRegion sp, outputRegion out]

def timingSafe : instruction → Bool
  | .C_SDSP _ | .C_LDSP _ | .C_ADDI16SP _ | .JAL _ => true
  | i => VarintPut.RISCV64.timingSafe i

def TimingClaim : Prop := sites.all (fun site => timingSafe site.instr) = true ∧
  VarintPut.RISCV64.sites.all (fun site => VarintPut.RISCV64.timingSafe site.instr) = true ∧
  TerminationClaim

def EffectsClaim : Prop := AcrossEntries fun p s base input _ _ _ =>
  ∃ u, Invocation p base s (callTrace p s base input) u ∧
    u.tags = s.tags ∧ u.sailOutput = s.sailOutput ∧ u.cycleCount = s.cycleCount ∧ u.choiceState = s.choiceState

def placedRequirements : Requirements where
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

def requirements : Requirements := @placedRequirements fixedPlacement

def PlacementClaim : Prop := ∀ p : CallPlacement, Equal (@placedRequirements p)

end Libp2p.MplexHeader.RISCV64
