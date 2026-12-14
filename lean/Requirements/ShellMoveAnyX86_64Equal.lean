import Reference.ShellMoveAny
import Requirements.CopyX86_64Equal

namespace Libp2p.ShellMoveAny.X86_64

open Libp2p.Copy.X86_64

/-- Append the disjoint SEND payload exactly after the occupied prefix. -/
def MoveClaim : Prop :=
  ∀ base s capacity used count, Entry base s count capacity →
    (readJob s).toJob = job capacity used count → used + count ≤ capacity →
    ∃ t, Serial base s t ∧ t.regs.rax = 0 ∧
      Shadow t.mem (reference (byteView s.mem) s.regs.rsi.toNat s.regs.rdx.toNat used count)

def requirements : Discv5.Baseline.Requirements :=
  { Libp2p.Copy.X86_64.requirements with reference := ReferenceClaim ∧ MoveClaim }

end Libp2p.ShellMoveAny.X86_64
