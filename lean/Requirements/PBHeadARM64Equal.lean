import Reference.PBHead
import Requirements.MplexHeaderARM64Equal

namespace Libp2p.PBHead.ARM64

open Discv5.Baseline
open Libp2p.MplexHeader.ARM64
open Arm64

def OutputMatches (s u : State) : Prop :=
  PBHead.Output u.mem.read8 (s.readReg64 .x1) (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0)))
    (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0 + 8#64)))

def ReferenceClaim : Prop := PBHead.WireClaim ∧ ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ u.readReg64 .x0 = 0 ∧ OutputMatches s u

/-- Two symbols at one linked entry share the exact code, ABI, frame and trace. -/
def requirements : Requirements :=
  { Libp2p.MplexHeader.ARM64.requirements with
    image := Discv5.Baseline.arm64Image PBVarint.arm64Image
    reference := ReferenceClaim }

end Libp2p.PBHead.ARM64
