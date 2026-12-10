import Requirements.VarintPutARM64

def main : IO Unit :=
  IO.println (toString (Libp2p.VarintPut.ARM64.requirements.image.map UInt8.toNat))
