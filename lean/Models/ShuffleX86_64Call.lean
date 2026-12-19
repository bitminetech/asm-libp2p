import Models.ShuffleX86_64Entry

namespace Libp2p.Shuffle.X86_64
open X86 Crypto.X86_64

def Draw (b : Word) (d r f : Relocation) (s t : Cpu) : Prop :=
  ∃ u v, RandomBelow.X86_64.Run (draw b d) r f s u v t

def CallSafe (b : Word) (d r f : Relocation) (s t : Cpu) : Prop :=
  RandomBelow.X86_64.Entry (draw b d) r f s ∧
  ∃ u v, RandomBelow.X86_64.Run (draw b d) r f s u v t ∧
    RandomBelow.X86_64.Safe (draw b d) r f s u v

end Libp2p.Shuffle.X86_64
