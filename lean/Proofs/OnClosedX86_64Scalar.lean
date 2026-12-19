import Proofs.OnClosedX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.OnClosed.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 5 => s.rip + 5 + (-27453)
  | 8 => s.rip + 2 + 85
  | 14 => s.rip + 2 + 60
  | 18 => s.rip + 2 + 32
  | 24 => s.rip + 5 + 85426
  | 27 => s.rip + 5 + (-2333)
  | _ => 0


end Libp2p.OnClosed.X86_64
