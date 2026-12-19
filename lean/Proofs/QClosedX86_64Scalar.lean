import Proofs.QClosedX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.QClosed.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 5 => s.rip + 5 + (-12109)
  | 8 => s.rip + 2 + 68
  | 14 => s.rip + 2 + 32
  | 20 => s.rip + 5 + 20835
  | 23 => s.rip + 5 + (-66924)
  | _ => 0


end Libp2p.QClosed.X86_64
