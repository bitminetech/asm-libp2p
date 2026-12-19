import Models.ShuffleRISCV64Entry

noncomputable section
namespace Libp2p.Shuffle.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

def Draw (b : Word) (d r f : Relocation) (s : CPU) (m : Machine) (t : CPU) (a : Machine) : Prop :=
  ∃ u j v k, RandomBelow.RISCV64.Run (draw b d) r f s m u j v k t a

def CallSafe (b : Word) (d r f : Relocation) (s : CPU) (m : Machine) (t : CPU) (a : Machine) : Prop :=
  RandomBelow.RISCV64.Entry (draw b d) r f s m ∧
  ∃ u j v k, RandomBelow.RISCV64.Run (draw b d) r f s m u j v k t a ∧
    RandomBelow.RISCV64.Safe (draw b d) r f s u j v k

end Libp2p.Shuffle.RISCV64
