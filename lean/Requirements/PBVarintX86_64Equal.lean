import Reference.PBVarint
import Requirements.MplexHeaderX86_64Equal

namespace Libp2p.PBVarint.X86_64

open Discv5.Baseline
open Libp2p.MplexHeader.X86_64
open X86

def OutputMatches (s u : Cpu) : Prop :=
  PBVarint.Output u.mem.read s.regs.rsi (UInt64.ofBitVec (s.mem.readSize .q s.regs.rdi))
    (UInt64.ofBitVec (s.mem.readSize .q (s.regs.rdi + 8#64)))

def ReferenceClaim : Prop := PBVarint.WireClaim ∧ ∀ base s, Entry base s →
  ∃ u, Retires base s (publicTrace base s) u ∧ u.regs.rax = 0 ∧ OutputMatches s u

/-- Two symbols at one linked entry share the exact code, ABI, frame and trace. -/
def requirements : Requirements :=
  { Libp2p.MplexHeader.X86_64.requirements with
    image := PBVarint.x86Image
    reference := ReferenceClaim }

end Libp2p.PBVarint.X86_64
