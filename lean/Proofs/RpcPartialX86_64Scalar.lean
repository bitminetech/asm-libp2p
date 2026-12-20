import Proofs.RpcPartialX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 7 => s.rip + 6 + 950
  | 18 => s.rip + 6 + 902
  | 46 => s.rip + 5 + (-36478)
  | 49 => s.rip + 6 + 180
  | 51 => s.rip + 6 + 728
  | 61 => s.rip + 6 + (-135)
  | 67 => s.rip + 2 + 37
  | 69 => s.rip + 2 + 49
  | 71 => s.rip + 2 + 58
  | 73 => s.rip + 6 + (-190)
  | 76 => s.rip + 5 + (-205)
  | 79 => s.rip + 5 + (-223)
  | 82 => s.rip + 5 + (-238)
  | 85 => s.rip + 5 + (-253)
  | 88 => s.rip + 6 + 543
  | 91 => s.rip + 6 + 525
  | 93 => s.rip + 6 + 512
  | 105 => s.rip + 2 + (-25)
  | 109 => s.rip + 5 + (-123093)
  | 113 => s.rip + 5 + (-75023)
  | 116 => s.rip + 2 + 101
  | 139 => s.rip + 2 + 12
  | 146 => s.rip + 6 + 253
  | 160 => s.rip + 5 + (-122116)
  | 162 => s.rip + 6 + 186
  | 177 => s.rip + 2 + 9
  | 183 => s.rip + 2 + 9
  | 196 => s.rip + 2 + (-25)
  | 198 => s.rip + 2 + 7
  | _ => 0


end Libp2p.RpcPartial.X86_64
