import Models.PromiseDropPeerARM64
import Models.PromiseDropPeerX86_64
import Models.PromiseDropPeerRISCV64
import Proofs.Baseline
import Lean.Data.Json

open Lean Libp2p.PromiseDropPeer

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson ((Discv5.Baseline.arm64Image ARM64.words).map UInt8.toNat)),
    ("x86_64", toJson (X86_64.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.image.map BitVec.toNat))
  ]).compress
