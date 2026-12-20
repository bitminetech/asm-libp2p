import Proofs.YamuxFrameX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 12 => s.rip + 6 + 1164
  | 65 => s.rip + 6 + 749
  | 67 => s.rip + 6 + 920
  | 70 => s.rip + 6 + 905
  | 80 => s.rip + 5 + (-85413)
  | 83 => s.rip + 6 + 841
  | 90 => s.rip + 6 + 579
  | 93 => s.rip + 5 + (-93862)
  | 104 => s.rip + 2 + 33
  | 107 => s.rip + 2 + 5
  | 108 => s.rip + 5 + 728
  | 111 => s.rip + 6 + 736
  | 112 => s.rip + 2 + 11
  | 132 => s.rip + 6 + 356
  | 163 => s.rip + 2 + 23
  | 174 => s.rip + 2 + 23
  | 185 => s.rip + 2 + 75
  | 188 => s.rip + 2 + 65
  | 203 => s.rip + 5 + (-12357)
  | 204 => s.rip + 5 + 252
  | 209 => s.rip + 6 + 223
  | 212 => s.rip + 5 + 206
  | 216 => s.rip + 6 + 187
  | 219 => s.rip + 6 + 170
  | 221 => s.rip + 2 + 64
  | 223 => s.rip + 2 + 27
  | 229 => s.rip + 2 + 93
  | 236 => s.rip + 2 + 62
  | 238 => s.rip + 2 + 27
  | 244 => s.rip + 2 + 29
  | 253 => s.rip + 2 + 25
  | 258 => s.rip + 5 + (-87158)
  | _ => 0


end Libp2p.YamuxFrame.X86_64
