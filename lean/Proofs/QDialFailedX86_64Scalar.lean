import Proofs.QDialFailedX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.QDialFailed.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 6 => s.rip + 5 + (-81522)
  | 9 => s.rip + 2 + 97
  | 15 => s.rip + 2 + 72
  | 19 => s.rip + 2 + 59
  | 23 => s.rip + 5 + (-1334)
  | 28 => s.rip + 5 + 31345
  | 31 => s.rip + 5 + (-56414)
  | _ => 0


end Libp2p.QDialFailed.X86_64
