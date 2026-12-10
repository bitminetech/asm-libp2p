import Models.VarintLengthARM64

def main : IO Unit :=
  IO.println (toString (Libp2p.VarintLength.ARM64.words.map BitVec.toNat))
