import Proofs.PBBytesX86_64Memory
namespace Libp2p.PBBytes.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 45000
set_option maxHeartbeats 6500000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request}


variable {m n : Mem}


def seq (d g : Val) (t : Cpu) : List (Fin 40) → Cpu
  | [] => t
  | j::js => seq d g (effectWith d g j t) js

theorem seq_back (t : Cpu) (xs : List (Fin 40)) : seq (-30) (-23) t xs = roll t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons j js ih => exact ih _

end Libp2p.PBBytes.X86_64
