import Reference.PBHead
import Requirements.MplexHeaderX86_64Equal

namespace Libp2p.PBHead.X86_64

open Discv5.Baseline
open Libp2p.MplexHeader.X86_64
open X86

def OutputMatches (s u : Cpu) : Prop :=
  PBHead.Output u.mem.read s.regs.rsi (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
    (UInt64.ofBitVec (s.mem.readSize .q (s.regs.rdi + 8#64)))

variable [placement : Placement]

def PlacedReferenceClaim : Prop := PBHead.WireClaim ∧ ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ u.regs.rax = 0 ∧ OutputMatches s u

/-- The linked type-2 alias and Mplex share the complete instruction image and execution. -/
def placedRequirements : Requirements :=
  { Libp2p.MplexHeader.X86_64.placedRequirements with reference := PlacedReferenceClaim }

def ReferenceClaim : Prop := @PlacedReferenceClaim fixedPlacement

def requirements : Requirements := @placedRequirements fixedPlacement

def PlacementClaim : Prop := ∀ p : Placement, Equal (@placedRequirements p)

end Libp2p.PBHead.X86_64
