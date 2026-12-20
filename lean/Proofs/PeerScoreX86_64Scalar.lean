import Proofs.PeerScoreX86_64Effects
namespace Libp2p.PeerScore.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 16 => s.rip + 6 + 676
  | 22 => s.rip + 5 + (-29475)
  | 28 => s.rip + 6 + 418
  | 36 => s.rip + 5 + (-210)
  | 42 => s.rip + 6 + 345
  | 53 => s.rip + 5 + (-29486)
  | 64 => s.rip + 6 + 154
  | 69 => s.rip + 2 + 6
  | 75 => s.rip + 2 + 23
  | 82 => s.rip + 2 + 5
  | 86 => s.rip + 2 + 8
  | 87 => s.rip + 2 + 12
  | 89 => s.rip + 2 + 10
  | 91 => s.rip + 2 + 4
  | 97 => s.rip + 2 + 40
  | 101 => s.rip + 2 + 22
  | 126 => s.rip + 5 + (-427)
  | 131 => s.rip + 2 + 33
  | 134 => s.rip + 2 + 8
  | 135 => s.rip + 2 + 12
  | 137 => s.rip + 2 + 10
  | 139 => s.rip + 2 + 4
  | 149 => s.rip + 5 + 137
  | 154 => s.rip + 2 + 29
  | 164 => s.rip + 2 + 31
  | 170 => s.rip + 2 + 4
  | _ => 0


end Libp2p.PeerScore.X86_64
