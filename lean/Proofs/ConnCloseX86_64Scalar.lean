import Proofs.ConnCloseX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnClose.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 11 => s.rip + 2 + 95
  | 12 => s.rip + 5 + 87051
  | 26 => s.rip + 5 + (-815)
  | 33 => s.rip + 5 + 17
  | _ => 0


end Libp2p.ConnClose.X86_64
