import Requirements.ShellNoConnresetARM64Equal
import Requirements.ShellNoConnresetX86_64Equal
import Lean.Data.Json

open Libp2p.ShellNoConnreset Lean

def main : IO Unit := do
  IO.println (Json.mkObj [("arm64",toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64",toJson (X86_64.requirements.image.map UInt8.toNat))])
