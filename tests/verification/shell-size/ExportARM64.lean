import Requirements.ShellSizeARM64Equal
import Lean.Data.Json

def main : IO Unit := do
  let bytes := Libp2p.ShellSize.ARM64.requirements.image
  IO.println (Lean.toJson (bytes.map UInt8.toNat)).compress
