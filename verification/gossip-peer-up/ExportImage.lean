import Requirements.GossipPeerUpARM64Equal
import Requirements.GossipPeerUpX86_64Equal
import Requirements.GossipPeerUpRISCV64Equal
import Requirements.DwRingARM64Equal
import Requirements.DwRingX86_64Equal
import Requirements.DwRingRISCV64Equal
import Requirements.ZeroARM64Equal
import Requirements.ZeroX86_64Equal
import Requirements.ZeroRISCV64Equal
import Requirements.StreamOpenARM64Equal
import Requirements.StreamOpenX86_64Equal
import Requirements.StreamOpenRISCV64Equal
import Requirements.StreamIndexARM64Equal
import Requirements.StreamIndexX86_64Equal
import Requirements.StreamIndexRISCV64Equal
import Lean.Data.Json

open Libp2p.GossipPeerUp Lean

def main : IO Unit := do
  IO.println (Lean.Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("dw_ring-arm64", toJson (Libp2p.DwRing.ARM64.requirements.image.map UInt8.toNat)),
    ("dw_ring-x86_64", toJson (Libp2p.DwRing.X86_64.requirements.image.map UInt8.toNat)),
    ("dw_ring-riscv64", toJson (Libp2p.DwRing.RISCV64.requirements.image.map UInt8.toNat)),
    ("zero-arm64", toJson (Libp2p.Zero.ARM64.requirements.image.map UInt8.toNat)),
    ("zero-x86_64", toJson (Libp2p.Zero.X86_64.requirements.image.map UInt8.toNat)),
    ("zero-riscv64", toJson (Libp2p.Zero.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_open-arm64", toJson (Libp2p.StreamOpen.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_open-x86_64", toJson (Libp2p.StreamOpen.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_open-riscv64", toJson (Libp2p.StreamOpen.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_index-arm64", toJson (Libp2p.StreamIndex.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_index-x86_64", toJson (Libp2p.StreamIndex.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_index-riscv64", toJson (Libp2p.StreamIndex.RISCV64.requirements.image.map UInt8.toNat))]).compress
