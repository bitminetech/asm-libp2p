import Models.CheckEventARM64
import Requirements.CheckAddrARM64Equal
import Models.CheckEventX86_64
import Requirements.CheckAddrX86_64Equal
import Models.CheckEventRISCV64
import Requirements.CheckAddrRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64", Json.mkObj [
      ("event", toJson ((Discv5.Baseline.arm64Image CheckEvent.ARM64.words).map UInt8.toNat)),
      ("check_addr", toJson (CheckAddr.ARM64.requirements.image.map UInt8.toNat))]),
    ("x86_64", Json.mkObj [
      ("event", toJson (CheckEvent.X86_64.image.map UInt8.toNat)),
      ("check_addr", toJson (CheckAddr.X86_64.requirements.image.map UInt8.toNat))]),
    ("riscv64", Json.mkObj [
      ("event", toJson ((CheckEvent.RISCV64.image.map UInt8.ofBitVec).map UInt8.toNat)),
      ("check_addr", toJson (CheckAddr.RISCV64.requirements.image.map UInt8.toNat))])]).compress
