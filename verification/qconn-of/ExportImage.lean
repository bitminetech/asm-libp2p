import Requirements.QConnOfARM64Equal
import Requirements.QConnOfX86_64Equal
import Requirements.QConnOfRISCV64Equal
import Models.QStreamBindARM64
import Models.QStreamBindX86_64
import Models.QStreamBindRISCV64
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson (Libp2p.QConnOf.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.QConnOf.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.QConnOf.RISCV64.requirements.image.map UInt8.toNat)),
    ("qstream-bind-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.QStreamBind.ARM64.words).map UInt8.toNat)),
    ("qstream-bind-x86_64", toJson (Libp2p.QStreamBind.X86_64.image.map UInt8.toNat)),
    ("qstream-bind-riscv64", toJson (Libp2p.QStreamBind.RISCV64.image.map BitVec.toNat))
  ]).compress
