import Requirements.MplexHeaderARM64Equal
import Requirements.MplexHeaderX86_64Equal
import Requirements.MplexHeaderRISCV64Equal
import Lean.Data.Json

open Lean

private def image (wrapper writer : List UInt8) (calls : List Nat) (delta : Nat) (returnOffsets : List Nat := []) : Json :=
  Json.mkObj [("wrapper", toJson (wrapper.map UInt8.toNat)), ("writer", toJson (writer.map UInt8.toNat)),
    ("call_offsets", toJson calls), ("writer_back", toJson delta),
    ("placement", toJson true), ("writer_sites", toJson returnOffsets)]

def main : IO Unit := do
  let arm := image Libp2p.MplexHeader.ARM64.requirements.image Libp2p.VarintPut.ARM64.requirements.image
    ([3, 7].map (fun i => 4 * i)) (-(Libp2p.MplexHeader.ARM64.writer 0)).toNat
  let x86 := image Libp2p.MplexHeader.X86_64.requirements.image Libp2p.VarintPut.X86_64.requirements.image
    [Libp2p.MplexHeader.X86_64.offsets[3]!, Libp2p.MplexHeader.X86_64.offsets[8]!]
    (-(Libp2p.MplexHeader.X86_64.writer 0)).toNat Libp2p.VarintPut.X86_64.offsets
  let riscv := image Libp2p.MplexHeader.RISCV64.requirements.image Libp2p.VarintPut.RISCV64.requirements.image
    [(Libp2p.MplexHeader.RISCV64.siteAt 4).offset, (Libp2p.MplexHeader.RISCV64.siteAt 9).offset]
    (-(Libp2p.MplexHeader.RISCV64.writer 0)).toNat
  IO.println (Json.mkObj [("arm64", arm), ("x86_64", x86), ("riscv64", riscv)]).compress
