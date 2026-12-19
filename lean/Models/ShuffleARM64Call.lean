import Models.ShuffleARM64Entry

namespace Libp2p.Shuffle.ARM64
open Arm64 Crypto.ARM64.Imported

def Draw (b : Word) (d r f : Relocation) (s t : State) : Prop :=
  ∃ u v, RandomBelow.ARM64.Run (draw b d) r f s u v t

def CallSafe (b : Word) (d r f : Relocation) (s t : State) : Prop :=
  RandomBelow.ARM64.Entry (draw b d) r f s ∧
  ∃ u v, RandomBelow.ARM64.Run (draw b d) r f s u v t ∧
    RandomBelow.ARM64.Safe (draw b d) r f s u v

end Libp2p.Shuffle.ARM64
