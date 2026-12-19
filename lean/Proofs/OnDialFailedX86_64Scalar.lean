import Proofs.OnDialFailedX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.OnDialFailed.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 5 => s.rip + 5 + (-27309)
  | 8 => s.rip + 2 + 91
  | 14 => s.rip + 2 + 66
  | 18 => s.rip + 2 + 38
  | 20 => s.rip + 2 + 47
  | 26 => s.rip + 5 + 85564
  | 29 => s.rip + 5 + (-2195)
  | _ => 0


end Libp2p.OnDialFailed.X86_64
