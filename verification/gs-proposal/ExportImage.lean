import Models.GsProposalARM64
import Models.GsProposalX86_64
import Models.GsProposalRISCV64
import Lean.Data.Json

open Lean Libp2p.GsProposal

def armImage : List UInt8 := ARM64.words.flatMap fun word =>
  (List.range 4).map fun i => UInt8.ofBitVec (word.extractLsb' (8 * i) 8)

def main : IO Unit :=
  let items := fun (bytes : List UInt8) => toJson (bytes.map UInt8.toNat)
  IO.println (Json.mkObj [
    ("arm64", items armImage), ("x86_64", items X86_64.image),
    ("riscv64", items (RISCV64.image.map UInt8.ofBitVec)), ("table", items table)]).compress
