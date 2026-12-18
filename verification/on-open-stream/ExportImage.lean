import Requirements.OnOpenStreamARM64Equal
import Requirements.OnOpenStreamX86_64Equal
import Requirements.OnOpenStreamRISCV64Equal
import Requirements.PeerARM64Equal
import Requirements.PeerX86_64Equal
import Requirements.PeerRISCV64Equal
import Requirements.HeapAllocARM64Equal
import Requirements.HeapAllocX86_64Equal
import Requirements.HeapAllocRISCV64Equal
import Requirements.CopyARM64Equal
import Requirements.CopyX86_64Equal
import Requirements.CopyRISCV64Equal
import Requirements.StreamOpenARM64Equal
import Requirements.StreamOpenX86_64Equal
import Requirements.StreamOpenRISCV64Equal
import Requirements.ActionReserveARM64Equal
import Requirements.ActionReserveX86_64Equal
import Requirements.ActionReserveRISCV64Equal
import Lean.Data.Json

open Libp2p.OnOpenStream Lean

def main : IO Unit := do
  IO.println (Lean.Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("peer-arm64", toJson ((@Libp2p.Peer.ARM64.requirements ARM64.peerPlacement).image.map UInt8.toNat)),
    ("peer-x86_64", toJson ((@Libp2p.Peer.X86_64.requirements X86_64.peerPlacement).image.map UInt8.toNat)),
    ("peer-riscv64", toJson ((@Libp2p.Peer.RISCV64.requirements RISCV64.peerPlacement).image.map UInt8.toNat)),
    ("heap_alloc-arm64", toJson (Libp2p.HeapAlloc.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_alloc-x86_64", toJson (Libp2p.HeapAlloc.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_alloc-riscv64", toJson (Libp2p.HeapAlloc.RISCV64.requirements.image.map UInt8.toNat)),
    ("copy-arm64", toJson (Libp2p.Copy.ARM64.requirements.image.map UInt8.toNat)),
    ("copy-x86_64", toJson (Libp2p.Copy.X86_64.requirements.image.map UInt8.toNat)),
    ("copy-riscv64", toJson (Libp2p.Copy.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_open-arm64", toJson (Libp2p.StreamOpen.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_open-x86_64", toJson (Libp2p.StreamOpen.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_open-riscv64", toJson (Libp2p.StreamOpen.RISCV64.requirements.image.map UInt8.toNat)),
    ("action-arm64", toJson (Libp2p.ActionReserve.ARM64.requirements.image.map UInt8.toNat)),
    ("action-x86_64", toJson (Libp2p.ActionReserve.X86_64.requirements.image.map UInt8.toNat)),
    ("action-riscv64", toJson (Libp2p.ActionReserve.RISCV64.requirements.image.map UInt8.toNat))]).compress
