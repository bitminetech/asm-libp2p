import Models.VarintLengthX86_64

def main : IO Unit :=
  IO.println (toString (Libp2p.VarintLength.X86_64.image.map UInt8.toNat))
