import Requirements.QuicEmitARM64Equal
import Requirements.QuicEmitX86_64Equal
import Requirements.QuicEmitRISCV64Equal
import Requirements.HandleARM64Equal
import Requirements.HeapFreeARM64Equal
import Requirements.HandleX86_64Equal
import Requirements.HeapFreeX86_64Equal
import Requirements.HandleRISCV64Equal
import Requirements.HeapFreeRISCV64Equal
import Lean.Data.Json

open Libp2p QuicEmit Lean

def main : IO Unit := do
  letI : StreamHandle.ARM64.Placement := ARM64.stream_handlePlacement
  letI : StreamHandle.X86_64.Placement := X86_64.stream_handlePlacement
  letI : QReset.X86_64.Placement := X86_64.qresetPlacement
  letI : StreamHandle.RISCV64.Placement := RISCV64.stream_handlePlacement
  letI : QReset.RISCV64.Placement := RISCV64.qresetPlacement
  IO.println (Lean.Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("qreset-arm64", toJson (QReset.ARM64.requirements.image.map UInt8.toNat)),
    ("qevent-arm64", toJson (QEvent.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_handle-arm64", toJson (StreamHandle.ARM64.requirements.image.map UInt8.toNat)),
    ("qroom-arm64", toJson (QRoom.ARM64.requirements.image.map UInt8.toNat)),
    ("chunk_take-arm64", toJson (ChunkTake.ARM64.requirements.image.map UInt8.toNat)),
    ("handle-arm64", toJson (Handle.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free-arm64", toJson (HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("qreset-x86_64", toJson (QReset.X86_64.requirements.image.map UInt8.toNat)),
    ("qevent-x86_64", toJson (QEvent.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_handle-x86_64", toJson (StreamHandle.X86_64.requirements.image.map UInt8.toNat)),
    ("qroom-x86_64", toJson (QRoom.X86_64.requirements.image.map UInt8.toNat)),
    ("chunk_take-x86_64", toJson (ChunkTake.X86_64.requirements.image.map UInt8.toNat)),
    ("handle-x86_64", toJson (Handle.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free-x86_64", toJson (HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("qreset-riscv64", toJson (QReset.RISCV64.requirements.image.map UInt8.toNat)),
    ("qevent-riscv64", toJson (QEvent.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_handle-riscv64", toJson (StreamHandle.RISCV64.requirements.image.map UInt8.toNat)),
    ("qroom-riscv64", toJson (QRoom.RISCV64.requirements.image.map UInt8.toNat)),
    ("chunk_take-riscv64", toJson (ChunkTake.RISCV64.requirements.image.map UInt8.toNat)),
    ("handle-riscv64", toJson (Handle.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free-riscv64", toJson (HeapFree.RISCV64.requirements.image.map UInt8.toNat))]).compress
