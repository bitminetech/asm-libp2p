import Requirements.QOpenedARM64Equal
import Requirements.QOpenedX86_64Equal
import Requirements.QOpenedRISCV64Equal
import Requirements.StreamARM64Equal
import Requirements.StreamX86_64Equal
import Requirements.StreamRISCV64Equal
import Requirements.StreamAbortARM64Equal
import Requirements.StreamAbortX86_64Equal
import Requirements.StreamAbortRISCV64Equal
import Requirements.QConnOfARM64Equal
import Requirements.QConnOfX86_64Equal
import Requirements.QConnOfRISCV64Equal
import Requirements.StreamNewARM64Equal
import Requirements.StreamNewX86_64Equal
import Requirements.StreamNewRISCV64Equal
import Requirements.QResetARM64Equal
import Requirements.QResetX86_64Equal
import Requirements.QResetRISCV64Equal
import Requirements.QStreamBindARM64Equal
import Requirements.QStreamBindX86_64Equal
import Requirements.QStreamBindRISCV64Equal
import Lean.Data.Json

open Libp2p.QOpened Lean

def main : IO Unit := do
  IO.println (Lean.Json.mkObj [
    ("arm64", toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64", toJson (X86_64.requirements.image.map UInt8.toNat)),
    ("riscv64", toJson (RISCV64.requirements.image.map UInt8.toNat)),
    ("stream-arm64", toJson ((@Libp2p.Stream.ARM64.requirements ARM64.streamPlacement).image.map UInt8.toNat)),
    ("stream-x86_64", toJson ((@Libp2p.Stream.X86_64.requirements X86_64.streamPlacement).image.map UInt8.toNat)),
    ("stream-riscv64", toJson ((@Libp2p.Stream.RISCV64.requirements RISCV64.streamPlacement).image.map UInt8.toNat)),
    ("stream_abort-arm64", toJson (Libp2p.StreamAbort.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_abort-x86_64", toJson (Libp2p.StreamAbort.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_abort-riscv64", toJson (Libp2p.StreamAbort.RISCV64.requirements.image.map UInt8.toNat)),
    ("qconn_of-arm64", toJson (Libp2p.QConnOf.ARM64.requirements.image.map UInt8.toNat)),
    ("qconn_of-x86_64", toJson (Libp2p.QConnOf.X86_64.requirements.image.map UInt8.toNat)),
    ("qconn_of-riscv64", toJson (Libp2p.QConnOf.RISCV64.requirements.image.map UInt8.toNat)),
    ("stream_new-arm64", toJson (Libp2p.StreamNew.ARM64.requirements.image.map UInt8.toNat)),
    ("stream_new-x86_64", toJson (Libp2p.StreamNew.X86_64.requirements.image.map UInt8.toNat)),
    ("stream_new-riscv64", toJson (Libp2p.StreamNew.RISCV64.requirements.image.map UInt8.toNat)),
    ("qreset-arm64", toJson (Libp2p.QReset.ARM64.requirements.image.map UInt8.toNat)),
    ("qreset-x86_64", toJson ((@Libp2p.QReset.X86_64.requirements X86_64.qResetPlacement).image.map UInt8.toNat)),
    ("qreset-riscv64", toJson ((@Libp2p.QReset.RISCV64.requirements RISCV64.qResetPlacement).image.map UInt8.toNat)),
    ("qstream_bind-arm64", toJson (Libp2p.QStreamBind.ARM64.requirements.image.map UInt8.toNat)),
    ("qstream_bind-x86_64", toJson (Libp2p.QStreamBind.X86_64.requirements.image.map UInt8.toNat)),
    ("qstream_bind-riscv64", toJson (Libp2p.QStreamBind.RISCV64.requirements.image.map UInt8.toNat))]).compress
