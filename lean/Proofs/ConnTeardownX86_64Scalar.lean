import Proofs.ConnTeardownX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnTeardown.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 14 => s.rip + 6 + 400
  | 58 => s.rip + 2 + 23
  | 69 => s.rip + 2 + 75
  | 72 => s.rip + 2 + 65
  | 87 => s.rip + 5 + (-4067)
  | 88 => s.rip + 5 + (-430)
  | 91 => s.rip + 6 + 329
  | 109 => s.rip + 6 + 382
  | 112 => s.rip + 5 + (-82830)
  | 115 => s.rip + 2 + 114
  | 140 => s.rip + 5 + (-58470)
  | 141 => s.rip + 5 + 242
  | 160 => s.rip + 5 + (-21242)
  | 161 => s.rip + 5 + 142
  | 166 => s.rip + 2 + 125
  | 170 => s.rip + 2 + 109
  | 179 => s.rip + 5 + (-114146)
  | 181 => s.rip + 2 + 53
  | 201 => s.rip + 5 + (-115184)
  | _ => 0


end Libp2p.ConnTeardown.X86_64
