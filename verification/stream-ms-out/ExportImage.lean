import Requirements.StreamQueueRISCV64Equal
import Requirements.MsPutRISCV64Equal
import Requirements.StreamQueueX86_64Equal
import Requirements.MsPutX86_64Equal
import Requirements.StreamQueueARM64Equal
import Requirements.MsPutARM64Equal
import Requirements.StreamMsOutARM64Equal
import Requirements.StreamMsOutX86_64Equal
import Requirements.StreamMsOutRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamMsOut Lean

def main : IO Unit := do
  let arm := Lean.Json.mkObj [
    ("entry", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("ms_put", toJson (Libp2p.MsPut.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.ARM64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.ARM64.requirements.image.map UInt8.toNat))]
  let x86 := Lean.Json.mkObj [
    ("entry", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("ms_put", toJson (Libp2p.MsPut.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.X86_64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.X86_64.requirements.image.map UInt8.toNat))]
  let rv := Lean.Json.mkObj [
    ("entry", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("ms_put", toJson (Libp2p.MsPut.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.RISCV64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.RISCV64.requirements.image.map UInt8.toNat))]
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
