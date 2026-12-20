import Models.PeerScoreRISCV64ABI
noncomputable section
namespace Libp2p.PeerScore.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Discv5.Baseline
open Discv5.RISCV64.LinuxRAM
open Binary64 (File)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
variable {c : Call} {p : Mapping} {s t u : Machine} {f : File}



def Allowed (c : Call) (a : Word) (n : Nat) := c.access a n ∨ (a = c.a.output ∧ n = 8)

def Safe (c : Call) (es : List Observation) :=
  ∀ o ∈ es, ∀ a n, o.data = some (a,n) → Allowed c a n

end Libp2p.PeerScore.RISCV64
