import Models.MsIsARM64
import Models.MsIsX86_64
import Models.MsIsRISCV64
import Lean.Data.Json

open Lean Libp2p.MsIs

def main : IO Unit :=
  let items := fun (bytes : List UInt8) => toJson (bytes.map UInt8.toNat)
  let arm := ARM64.words.flatMap fun word =>
    (List.range 4).map fun i => UInt8.ofBitVec (word.extractLsb' (8 * i) 8)
  IO.println (Json.mkObj [("arm64", items arm), ("x86_64", items X86_64.image),
    ("riscv64", items (RISCV64.image.map UInt8.ofBitVec))]).compress
