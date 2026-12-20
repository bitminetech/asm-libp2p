import Proofs.RpcMsgX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcMsg.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 35 => s.rip + 5 + (-34164)
  | 38 => s.rip + 6 + 182
  | 40 => s.rip + 6 + 1003
  | 52 => s.rip + 2 + 39
  | 54 => s.rip + 6 + (-157)
  | 59 => s.rip + 5 + (-186)
  | 61 => s.rip + 2 + 36
  | 63 => s.rip + 6 + (-202)
  | 68 => s.rip + 5 + (-228)
  | 70 => s.rip + 6 + (-238)
  | 73 => s.rip + 5 + (-255)
  | 76 => s.rip + 6 + 813
  | 78 => s.rip + 6 + 800
  | 90 => s.rip + 2 + (-25)
  | 94 => s.rip + 5 + (-120766)
  | 98 => s.rip + 5 + (-72696)
  | 101 => s.rip + 6 + 673
  | 111 => s.rip + 6 + 626
  | 114 => s.rip + 2 + 17
  | 118 => s.rip + 2 + 53
  | 127 => s.rip + 5 + (-27029)
  | 128 => s.rip + 5 + 545
  | 134 => s.rip + 6 + 511
  | 139 => s.rip + 2 + 14
  | 143 => s.rip + 2 + (-40)
  | 160 => s.rip + 2 + 5
  | 161 => s.rip + 5 + 412
  | 170 => s.rip + 5 + (-18763)
  | 173 => s.rip + 6 + 334
  | 178 => s.rip + 2 + 33
  | 187 => s.rip + 2 + (-25)
  | 246 => s.rip + 2 + (-25)
  | _ => 0


end Libp2p.RpcMsg.X86_64
