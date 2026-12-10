import Models.VarintLengthRISCV64

def main : IO Unit :=
  IO.println (toString (Libp2p.VarintLength.RISCV64.image.map BitVec.toNat))
