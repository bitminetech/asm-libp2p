import Requirements.MuxEndFrameARM64Equal
import Requirements.MuxEndFrameX86_64Equal
import Requirements.MuxEndFrameRISCV64Equal
import Lean.Data.Json

open Libp2p.MuxEndFrame Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("stream_remote_fin-arm64", toJson (Libp2p.StreamRemoteFin.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_remote_fin-x86_64", toJson (Libp2p.StreamRemoteFin.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_remote_fin-riscv64", toJson (Libp2p.StreamRemoteFin.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_kill-arm64", toJson (Libp2p.StreamKill.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_kill-x86_64", toJson (Libp2p.StreamKill.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_kill-riscv64", toJson (Libp2p.StreamKill.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_free-arm64", toJson (Libp2p.StreamFree.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_free-x86_64", toJson (Libp2p.StreamFree.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_free-riscv64", toJson (Libp2p.StreamFree.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_reset-arm64", toJson (Libp2p.StreamReset.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_reset-x86_64", toJson (Libp2p.StreamReset.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_reset-riscv64", toJson (Libp2p.StreamReset.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free-arm64", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free-x86_64", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free-riscv64", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat))])
