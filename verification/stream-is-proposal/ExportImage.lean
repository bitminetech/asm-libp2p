import Requirements.StreamIsProposalARM64Equal
import Requirements.StreamIsProposalX86_64Equal
import Requirements.StreamIsProposalRISCV64Equal
import Lean.Data.Json

open Libp2p.StreamIsProposal Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
