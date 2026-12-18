import Requirements.StreamOpenARM64Equal
import Requirements.StreamOpenX86_64Equal
import Requirements.StreamOpenRISCV64Equal
import Requirements.StreamNewARM64Equal
import Requirements.StreamNewX86_64Equal
import Requirements.StreamNewRISCV64Equal
import Requirements.StreamMsOutARM64Equal
import Requirements.StreamMsOutX86_64Equal
import Requirements.StreamMsOutRISCV64Equal
import Requirements.StreamProposeARM64Equal
import Requirements.StreamProposeX86_64Equal
import Requirements.StreamProposeRISCV64Equal
import Requirements.StreamFreeARM64Equal
import Requirements.StreamFreeX86_64Equal
import Requirements.StreamFreeRISCV64Equal
import Requirements.HeapFreeARM64Equal
import Requirements.HeapFreeX86_64Equal
import Requirements.HeapFreeRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamOpen Lean

def main : IO Unit := do
  IO.println (Lean.Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_new-arm64", toJson (Libp2p.StreamNew.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_new-x86_64", toJson (Libp2p.StreamNew.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_new-riscv64", toJson (Libp2p.StreamNew.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_ms_out-arm64", toJson (Libp2p.StreamMsOut.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_ms_out-x86_64", toJson (Libp2p.StreamMsOut.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_ms_out-riscv64", toJson (Libp2p.StreamMsOut.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_propose-arm64", toJson (Libp2p.StreamPropose.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_propose-x86_64", toJson (Libp2p.StreamPropose.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_propose-riscv64", toJson (Libp2p.StreamPropose.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_free-arm64", toJson (Libp2p.StreamFree.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_free-x86_64", toJson (Libp2p.StreamFree.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_free-riscv64", toJson (Libp2p.StreamFree.RISCV64.requirements.image.map UInt8.toNat)),
    ("heap_free-arm64", toJson (Libp2p.HeapFree.ARM64.requirements.image.map UInt8.toNat)),
    ("heap_free-x86_64", toJson (Libp2p.HeapFree.X86_64.requirements.image.map UInt8.toNat)),
    ("heap_free-riscv64", toJson (Libp2p.HeapFree.RISCV64.requirements.image.map UInt8.toNat))]).compress
