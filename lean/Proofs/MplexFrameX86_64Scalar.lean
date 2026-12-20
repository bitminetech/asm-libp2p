import Proofs.MplexFrameX86_64Effects
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

def destination (i : Nat) (s : Cpu) : Word :=
  match i with
  | 12 => s.rip + 6 + 879
  | 16 => s.rip + 6 + 861
  | 20 => s.rip + 6 + 843
  | 36 => s.rip + 5 + (-87674)
  | 42 => s.rip + 2 + 118
  | 44 => s.rip + 6 + 722
  | 50 => s.rip + 5 + (-94970)
  | 53 => s.rip + 6 + 702
  | 65 => s.rip + 5 + (-87731)
  | 66 => s.rip + 5 + 639
  | 68 => s.rip + 6 + 629
  | 72 => s.rip + 5 + (-95254)
  | 82 => s.rip + 2 + 33
  | 85 => s.rip + 6 + 551
  | 88 => s.rip + 5 + 532
  | 90 => s.rip + 2 + 9
  | 92 => s.rip + 2 + 7
  | 97 => s.rip + 6 + 489
  | 113 => s.rip + 6 + 356
  | 144 => s.rip + 2 + 23
  | 155 => s.rip + 2 + 23
  | 166 => s.rip + 2 + 75
  | 169 => s.rip + 2 + 65
  | 184 => s.rip + 5 + (-13772)
  | 185 => s.rip + 2 + 25
  | 190 => s.rip + 5 + (-88343)
  | _ => 0


end Libp2p.MplexFrame.X86_64
