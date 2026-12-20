import Proofs.RpcSubX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcSub.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 34 => s.rip + 5 + (-32991)
  | 37 => s.rip + 6 + 214
  | 39 => s.rip + 6 + 943
  | 51 => s.rip + 2 + 39
  | 53 => s.rip + 6 + (-157)
  | 58 => s.rip + 5 + (-186)
  | 60 => s.rip + 6 + (-196)
  | 62 => s.rip + 2 + 23
  | 64 => s.rip + 2 + 7
  | 67 => s.rip + 5 + (-225)
  | 69 => s.rip + 6 + (-235)
  | 71 => s.rip + 2 + 17
  | 74 => s.rip + 5 + (-258)
  | 76 => s.rip + 6 + (-268)
  | 80 => s.rip + 5 + (-287)
  | 83 => s.rip + 6 + 721
  | 85 => s.rip + 6 + 708
  | 97 => s.rip + 2 + (-25)
  | 101 => s.rip + 5 + (-119625)
  | 105 => s.rip + 5 + (-71555)
  | 108 => s.rip + 2 + 80
  | 111 => s.rip + 6 + 570
  | 118 => s.rip + 6 + 531
  | 121 => s.rip + 2 + 17
  | 125 => s.rip + 2 + (-36)
  | 147 => s.rip + 2 + 15
  | 149 => s.rip + 6 + 400
  | 150 => s.rip + 5 + 223
  | 155 => s.rip + 5 + (-61099)
  | 157 => s.rip + 6 + 364
  | 160 => s.rip + 6 + 202
  | 163 => s.rip + 6 + 129
  | 180 => s.rip + 2 + (-17)
  | 191 => s.rip + 2 + (-25)
  | 203 => s.rip + 5 + 140
  | 208 => s.rip + 2 + 27
  | 213 => s.rip + 5 + (-54203)
  | 234 => s.rip + 2 + 3
  | _ => 0


end Libp2p.RpcSub.X86_64
