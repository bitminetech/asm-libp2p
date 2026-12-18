import Requirements.MplexEmitARM64Equal
import Requirements.MplexEmitX86_64Equal
import Requirements.MplexEmitRISCV64Equal
import Requirements.HeapFreeARM64Equal
import Requirements.HeapFreeX86_64Equal
import Requirements.HeapFreeRISCV64Equal
import Lean.Data.Json

open Libp2p MplexEmit Lean

def main : IO Unit := do
  IO.println (Lean.Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("mplex_header-arm64", toJson ((@MplexHeader.ARM64.placedRequirements ARM64.placement).image.map UInt8.toNat)),
    ("chunk_take-arm64", toJson (ChunkTake.ARM64.requirements.image.map UInt8.toNat)),
    ("varint_put-arm64", toJson (VarintPut.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free-arm64", toJson (HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("mplex_header-x86_64", toJson ((@MplexHeader.X86_64.placedRequirements X86_64.placement).image.map UInt8.toNat)),
    ("chunk_take-x86_64", toJson (ChunkTake.X86_64.requirements.image.map UInt8.toNat)),
    ("varint_put-x86_64", toJson (VarintPut.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free-x86_64", toJson (HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("mplex_header-riscv64", toJson ((@MplexHeader.RISCV64.placedRequirements RISCV64.placement).image.map UInt8.toNat)),
    ("chunk_take-riscv64", toJson (ChunkTake.RISCV64.requirements.image.map UInt8.toNat)),
    ("varint_put-riscv64", toJson (VarintPut.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free-riscv64", toJson (HeapFree.RISCV64.requirements.image.map UInt8.toNat))]).compress
