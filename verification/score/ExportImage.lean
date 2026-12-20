import Models.PeerScoreARM64
import Requirements.IpCountARM64Equal
import Requirements.ParamsARM64Equal
import Requirements.PeerIdxARM64Equal
import Requirements.PeerTopicAtARM64Equal
import Models.PeerScoreX86_64
import Requirements.IpCountX86_64Equal
import Requirements.ParamsX86_64Equal
import Requirements.PeerIdxX86_64Equal
import Requirements.PeerTopicAtX86_64Equal
import Models.PeerScoreRISCV64
import Requirements.IpCountRISCV64Equal
import Requirements.ParamsRISCV64Equal
import Requirements.PeerIdxRISCV64Equal
import Requirements.PeerTopicAtRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("score", toJson ((Discv5.Baseline.arm64Image PeerScore.ARM64.words).map UInt8.toNat)),
      ("ip_count", toJson (Libp2p.IpCount.ARM64.requirements.image.map UInt8.toNat)),
      ("params", toJson (Libp2p.Params.ARM64.requirements.image.map UInt8.toNat)),
      ("peer_idx", toJson (Libp2p.PeerIdx.ARM64.requirements.image.map UInt8.toNat)),
      ("pt", toJson (Libp2p.PeerTopicAt.ARM64.requirements.image.map UInt8.toNat))]),
    ("x86_64", Json.mkObj [
      ("score", toJson (PeerScore.X86_64.image.map UInt8.toNat)),
      ("ip_count", toJson (Libp2p.IpCount.X86_64.requirements.image.map UInt8.toNat)),
      ("params", toJson (Libp2p.Params.X86_64.requirements.image.map UInt8.toNat)),
      ("peer_idx", toJson (Libp2p.PeerIdx.X86_64.requirements.image.map UInt8.toNat)),
      ("pt", toJson (Libp2p.PeerTopicAt.X86_64.requirements.image.map UInt8.toNat))]),
    ("riscv64", Json.mkObj [
      ("score", toJson ((PeerScore.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("ip_count", toJson (Libp2p.IpCount.RISCV64.requirements.image.map UInt8.toNat)),
      ("params", toJson (Libp2p.Params.RISCV64.requirements.image.map UInt8.toNat)),
      ("peer_idx", toJson (Libp2p.PeerIdx.RISCV64.requirements.image.map UInt8.toNat)),
      ("pt", toJson (Libp2p.PeerTopicAt.RISCV64.requirements.image.map UInt8.toNat))])]).compress
