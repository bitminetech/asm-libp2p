import Models.HashARM64
import Models.HashX86_64
import Models.HashRISCV64
import Models.SeenArgsKeepARM64
import Models.SeenArgsKeepX86_64
import Models.SeenArgsKeepRISCV64
import Models.SeenArgsARM64
import Models.SeenArgsX86_64
import Models.SeenArgsRISCV64
import Models.McArgsARM64
import Models.McArgsX86_64
import Models.McArgsRISCV64
import Proofs.Baseline
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.Hash.ARM64.words).map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.Hash.X86_64.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.Hash.RISCV64.image.map BitVec.toNat)),
    ("seen-args-keep-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.SeenArgsKeep.ARM64.words).map UInt8.toNat)),
    ("seen-args-keep-x86_64", toJson (Libp2p.SeenArgsKeep.X86_64.image.map UInt8.toNat)),
    ("seen-args-keep-riscv64", toJson (Libp2p.SeenArgsKeep.RISCV64.image.map BitVec.toNat)),
    ("seen-args-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.SeenArgs.ARM64.words).map UInt8.toNat)),
    ("seen-args-x86_64", toJson (Libp2p.SeenArgs.X86_64.image.map UInt8.toNat)),
    ("seen-args-riscv64", toJson (Libp2p.SeenArgs.RISCV64.image.map BitVec.toNat)),
    ("mc-args-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.McArgs.ARM64.words).map UInt8.toNat)),
    ("mc-args-x86_64", toJson (Libp2p.McArgs.X86_64.image.map UInt8.toNat)),
    ("mc-args-riscv64", toJson (Libp2p.McArgs.RISCV64.image.map BitVec.toNat))
  ]).compress
