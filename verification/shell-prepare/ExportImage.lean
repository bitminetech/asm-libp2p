import Requirements.ShellPrepareARM64Equal
import Requirements.ShellPrepareX86_64Equal
import Lean.Data.Json

open Libp2p.ShellPrepare Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("arm64-fcntl",toJson (Libp2p.ShellFcntl.ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64-fcntl",toJson (Libp2p.ShellFcntl.X86_64.requirements.image.map UInt8.toNat)),
    ("arm64",toJson (ARM64.requirements.image.map UInt8.toNat)),
    ("x86_64",toJson (X86_64.requirements.image.map UInt8.toNat))])
