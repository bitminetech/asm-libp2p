import Requirements.VarintPutRISCV64

def main : IO Unit :=
  IO.println (toString (Libp2p.VarintPut.RISCV64.requirements.image.map UInt8.toNat))
