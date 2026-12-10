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

def ReferenceClaim : Prop := PBVarint.WireClaim ∧ AcrossEntries fun p s base input out _ _ =>
  ∃ u, Invocation p base s (callTrace p s base input) u ∧
    u.regs.get? .x10 = some 0#64 ∧ OutputMatches p s u input out

/-- Two symbols at one linked entry share the exact code, ABI, frame and trace. -/
def requirements : Requirements :=
  { Libp2p.MplexHeader.RISCV64.requirements with
    image := PBVarint.riscvImage.map UInt8.ofBitVec
    reference := ReferenceClaim }

end Libp2p.PBVarint.RISCV64
