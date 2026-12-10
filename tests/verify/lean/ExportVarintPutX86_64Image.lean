import Requirements.VarintPutX86_64

def main : IO Unit :=
  IO.println (toString (Libp2p.VarintPut.X86_64.requirements.image.map UInt8.toNat))
