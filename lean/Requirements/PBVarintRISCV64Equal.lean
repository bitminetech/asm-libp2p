import Reference.PBVarint
import Requirements.MplexHeaderRISCV64Equal

namespace Libp2p.PBVarint.RISCV64

open Discv5.Baseline
open Libp2p.MplexHeader.RISCV64
open LeanRV64D Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (Machine)

def OutputMatches (p : Placement) (s u : Machine) (input out : Address) : Prop :=
  PBVarint.Output (p.view u).byteAt out (UInt64.ofBitVec (mappedBytes (p.view s) input 8))
    (UInt64.ofBitVec (mappedBytes (p.view s) (input + 8#64) 8))

variable [placement : CallPlacement]

def PlacedReferenceClaim : Prop := PBVarint.WireClaim ∧ AcrossEntries fun p s base input out _ _ =>
  ∃ u, Invocation p base s (callTrace p s base input) u ∧
    u.regs.get? .x10 = some 0#64 ∧ OutputMatches p s u input out

/-- The linked protobuf alias and Mplex share the complete instruction image and execution. -/
def placedRequirements : Requirements :=
  { Libp2p.MplexHeader.RISCV64.placedRequirements with reference := PlacedReferenceClaim }

def ReferenceClaim : Prop := @PlacedReferenceClaim fixedPlacement

def requirements : Requirements := @placedRequirements fixedPlacement

def PlacementClaim : Prop := ∀ p : CallPlacement, Equal (@placedRequirements p)

end Libp2p.PBVarint.RISCV64
