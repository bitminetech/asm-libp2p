import Requirements.YamuxEmitARM64Equal
import Requirements.YamuxEmitX86_64Equal
import Requirements.YamuxEmitRISCV64Equal
import Requirements.HeapFreeARM64Equal
import Requirements.HeapFreeX86_64Equal
import Requirements.HeapFreeRISCV64Equal
import Lean.Data.Json

open Libp2p YamuxEmit Lean

def main : IO Unit := do
  IO.println (Lean.Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("yamux_header-arm64", toJson (YamuxHeader.ARM64.requirements.image.map UInt8.toNat)),
    ("chunk_take-arm64", toJson (ChunkTake.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free-arm64", toJson (HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("yamux_header-x86_64", toJson (YamuxHeader.X86_64.requirements.image.map UInt8.toNat)),
    ("chunk_take-x86_64", toJson (ChunkTake.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free-x86_64", toJson (HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("yamux_header-riscv64", toJson (YamuxHeader.RISCV64.requirements.image.map UInt8.toNat)),
    ("chunk_take-riscv64", toJson (ChunkTake.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free-riscv64", toJson (HeapFree.RISCV64.requirements.image.map UInt8.toNat))]).compress
