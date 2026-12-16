import Requirements.YamuxStreamARM64Equal
import Requirements.YamuxStreamX86_64Equal
import Requirements.YamuxStreamRISCV64Equal
import Requirements.MuxFindARM64Equal
import Requirements.MuxFindX86_64Equal
import Requirements.MuxFindRISCV64Equal
import Requirements.MuxRstARM64Equal
import Requirements.MuxRstX86_64Equal
import Requirements.MuxRstRISCV64Equal
import Requirements.StreamNewARM64Equal
import Requirements.StreamNewX86_64Equal
import Requirements.StreamNewRISCV64Equal
import Requirements.AllocSlotARM64Equal
import Requirements.AllocSlotX86_64Equal
import Requirements.AllocSlotRISCV64Equal
import Lean.Data.Json

open Libp2p.YamuxStream Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("mux_find-arm64", toJson (Libp2p.MuxFind.ARM64.requirements.image.map UInt8.toNat)),
    ("mux_find-x86_64", toJson (Libp2p.MuxFind.X86_64.requirements.image.map UInt8.toNat)),
    ("mux_find-riscv64", toJson (Libp2p.MuxFind.RISCV64.requirements.image.map UInt8.toNat)),
    ("mux_rst-arm64", toJson (Libp2p.MuxRst.ARM64.requirements.image.map UInt8.toNat)),
    ("mux_rst-x86_64", toJson (Libp2p.MuxRst.X86_64.requirements.image.map UInt8.toNat)),
    ("mux_rst-riscv64", toJson (Libp2p.MuxRst.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_new-arm64", toJson (Libp2p.StreamNew.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_new-x86_64", toJson (Libp2p.StreamNew.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_new-riscv64", toJson (Libp2p.StreamNew.RISCV64.requirements.image.map UInt8.toNat)),
    ("alloc_slot-arm64", toJson (Libp2p.AllocSlot.ARM64.requirements.image.map UInt8.toNat)),
    ("alloc_slot-x86_64", toJson (Libp2p.AllocSlot.X86_64.requirements.image.map UInt8.toNat)),
    ("alloc_slot-riscv64", toJson (Libp2p.AllocSlot.RISCV64.requirements.image.map UInt8.toNat))]).compress
