import Models.IdLessARM64
import Models.IdLessX86_64
import Models.IdLessRISCV64
import Models.HandleARM64
import Models.HandleX86_64
import Models.HandleRISCV64
import Models.PeerOtherARM64
import Models.PeerOtherX86_64
import Models.PeerOtherRISCV64
import Models.PeerConnsARM64
import Models.PeerConnsX86_64
import Models.PeerConnsRISCV64
import Proofs.Baseline
import Lean.Data.Json

open Lean

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.IdLess.ARM64.words).map UInt8.toNat)),
    ("x86_64", toJson (Libp2p.IdLess.X86_64.image.map UInt8.toNat)),
    ("riscv64", toJson (Libp2p.IdLess.RISCV64.image.map BitVec.toNat)),
    ("handle-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.Handle.ARM64.words).map UInt8.toNat)),
    ("handle-x86_64", toJson (Libp2p.Handle.X86_64.image.map UInt8.toNat)),
    ("handle-riscv64", toJson (Libp2p.Handle.RISCV64.image.map BitVec.toNat)),
    ("peer_other-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.PeerOther.ARM64.words).map UInt8.toNat)),
    ("peer_other-x86_64", toJson (Libp2p.PeerOther.X86_64.image.map UInt8.toNat)),
    ("peer_other-riscv64", toJson (Libp2p.PeerOther.RISCV64.image.map BitVec.toNat)),
    ("peer_conns-arm64", toJson ((Discv5.Baseline.arm64Image Libp2p.PeerConns.ARM64.words).map UInt8.toNat)),
    ("peer_conns-x86_64", toJson (Libp2p.PeerConns.X86_64.image.map UInt8.toNat)),
    ("peer_conns-riscv64", toJson (Libp2p.PeerConns.RISCV64.image.map BitVec.toNat))
  ]).compress
