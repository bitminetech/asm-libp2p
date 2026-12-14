import Lean
import Requirements.ByteComparisonARM64Equal
import Requirements.ByteComparisonX86_64Equal
import Requirements.ByteComparisonRISCV64Equal
import Requirements.ByteEqualityARM64Equal
import Requirements.ByteEqualityX86_64Equal
import Requirements.ByteEqualityRISCV64Equal
import Requirements.PeerFindARM64Equal
import Requirements.PeerFindX86_64Equal
import Requirements.PeerFindRISCV64Equal

open Lean

def main : IO Unit :=
  IO.println <| Json.compress <| Json.mkObj [
    ("arm64", toJson (Libp2p.PeerFind.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.PeerFind.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.PeerFind.RISCV64.requirements.image.map UInt8.toNat)),
    ("compare", Json.mkObj [
      ("arm64", toJson (Libp2p.ByteComparison.ARM64.requirements.image.map UInt8.toNat)),
      ("x86_64", toJson (Libp2p.ByteComparison.X86_64.requirements.image.map UInt8.toNat)),
      ("riscv64", toJson (Libp2p.ByteComparison.RISCV64.requirements.image.map UInt8.toNat))]),
    ("equal", Json.mkObj [
      ("arm64", toJson (Libp2p.ByteEquality.ARM64.requirements.image.map UInt8.toNat)),
      ("x86_64", toJson (Libp2p.ByteEquality.X86_64.requirements.image.map UInt8.toNat)),
      ("riscv64", toJson (Libp2p.ByteEquality.RISCV64.requirements.image.map UInt8.toNat))])]
