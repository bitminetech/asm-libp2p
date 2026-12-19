import Proofs.OnDisconnectX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.OnDisconnect.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 6 => s.rip + 5 + (-25330)
  | 9 => s.rip + 6 + 148
  | 28 => s.rip + 5 + 5156
  | 31 => s.rip + 2 + 5
  | 38 => s.rip + 5 + 246
  | 41 => s.rip + 2 + (-77)
  | _ => 0


end Libp2p.OnDisconnect.X86_64
