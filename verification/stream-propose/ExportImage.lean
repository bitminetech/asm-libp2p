import Requirements.GsProposalRISCV64Equal
import Requirements.MsProtoPutRISCV64Equal
import Requirements.StreamMsProtoRISCV64Equal
import Requirements.StreamProposeRISCV64Equal
import Requirements.GsProposalX86_64Equal
import Requirements.MsProtoPutX86_64Equal
import Requirements.StreamMsProtoX86_64Equal
import Requirements.StreamProposeX86_64Equal
import Requirements.GsProposalARM64Equal
import Requirements.MsProtoPutARM64Equal
import Requirements.StreamMsProtoARM64Equal
import Requirements.StreamProposeARM64Equal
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

open Libp2p.StreamPropose Lean

def main : IO Unit := do
  let arm := Lean.Json.mkObj [
    ("entry", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("ms_put", toJson (Libp2p.MsPut.ARM64.requirements.image.map UInt8.toNat)),
    ("gs_proposal", toJson (Libp2p.GsProposal.ARM64.requirements.image.map UInt8.toNat)),
    ("ms_put_proto", toJson (Libp2p.MsProtoPut.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_ms_proto", toJson (Libp2p.StreamMsProto.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_ms_out", toJson (Libp2p.StreamMsOut.ARM64.requirements.image.map UInt8.toNat)),
    ("table", toJson (Libp2p.GsProposal.table.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.ARM64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.ARM64.requirements.image.map UInt8.toNat))]
  let x86 := Lean.Json.mkObj [
    ("entry", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("ms_put", toJson (Libp2p.MsPut.X86_64.requirements.image.map UInt8.toNat)),
    ("gs_proposal", toJson (Libp2p.GsProposal.X86_64.requirements.image.map UInt8.toNat)),
    ("ms_put_proto", toJson (Libp2p.MsProtoPut.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_ms_proto", toJson (Libp2p.StreamMsProto.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_ms_out", toJson (Libp2p.StreamMsOut.X86_64.requirements.image.map UInt8.toNat)),
    ("table", toJson (Libp2p.GsProposal.table.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.X86_64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.X86_64.requirements.image.map UInt8.toNat))]
  let rv := Lean.Json.mkObj [
    ("entry", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("ms_put", toJson (Libp2p.MsPut.RISCV64.requirements.image.map UInt8.toNat)),
    ("gs_proposal", toJson (Libp2p.GsProposal.RISCV64.requirements.image.map UInt8.toNat)),
    ("ms_put_proto", toJson (Libp2p.MsProtoPut.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_ms_proto", toJson (Libp2p.StreamMsProto.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_ms_out", toJson (Libp2p.StreamMsOut.RISCV64.requirements.image.map UInt8.toNat)),
    ("table", toJson (Libp2p.GsProposal.table.map UInt8.toNat)),
    ("stream_queue", toJson (Libp2p.StreamQueue.RISCV64.requirements.image.map UInt8.toNat)),
    ("gs_alloc", toJson (Libp2p.GSAlloc.RISCV64.requirements.image.map UInt8.toNat))]
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
