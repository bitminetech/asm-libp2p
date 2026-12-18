import Reference.RandomBlock

namespace Libp2p.RandomBelow
abbrev Word := RandomBlock.Word
abbrev word := RandomBlock.word

def low (block : RandomBlock.Block) : Word :=
  block[7].toBitVec ++ block[6].toBitVec ++ block[5].toBitVec ++ block[4].toBitVec ++
  block[3].toBitVec ++ block[2].toBitVec ++ block[1].toBitVec ++ block[0].toBitVec

def reference (seed : RandomBlock.Seed) (bound : Word) :=
  low (RandomBlock.reference seed) % bound

end Libp2p.RandomBelow
