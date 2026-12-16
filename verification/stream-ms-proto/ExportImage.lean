import Requirements.StreamQueueRISCV64Equal
import Requirements.MsProtoPutRISCV64Equal
import Requirements.StreamQueueX86_64Equal
import Requirements.MsProtoPutX86_64Equal
import Requirements.StreamQueueARM64Equal
import Requirements.MsProtoPutARM64Equal
import Requirements.StreamMsProtoARM64Equal
import Requirements.StreamMsProtoX86_64Equal
import Requirements.StreamMsProtoRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamMsProto Lean

def main : IO Unit := do
  let arm := Lean.Json.mkObj [
    ("entry", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("ms_put_proto", toJson (Libp2p.MsProtoPut.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.ARM64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.ARM64.requirements.image.map UInt8.toNat))]
  let x86 := Lean.Json.mkObj [
    ("entry", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("ms_put_proto", toJson (Libp2p.MsProtoPut.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.X86_64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.X86_64.requirements.image.map UInt8.toNat))]
  let rv := Lean.Json.mkObj [
    ("entry", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("ms_put_proto", toJson (Libp2p.MsProtoPut.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.RISCV64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.RISCV64.requirements.image.map UInt8.toNat))]
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
