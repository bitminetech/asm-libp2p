import Reference.PBVarint
import Requirements.MplexHeaderARM64Equal

namespace Libp2p.PBVarint.ARM64

open Discv5.Baseline
open Libp2p.MplexHeader.ARM64
open Arm64

def OutputMatches (s u : State) : Prop :=
  PBVarint.Output u.mem.read8 (s.readReg64 .x1) (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0 + 8#64)))

variable [placement : Placement]

def PlacedReferenceClaim : Prop := PBVarint.WireClaim ∧ ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ u.readReg64 .x0 = 0 ∧ OutputMatches s u

/-- The linked protobuf alias and Mplex share the complete instruction image and execution. -/
def placedRequirements : Requirements :=
  { Libp2p.MplexHeader.ARM64.placedRequirements with reference := PlacedReferenceClaim }

def ReferenceClaim : Prop := @PlacedReferenceClaim fixedPlacement

def requirements : Requirements := @placedRequirements fixedPlacement

def PlacementClaim : Prop := ∀ p : Placement, Equal (@placedRequirements p)

end Libp2p.PBVarint.ARM64
