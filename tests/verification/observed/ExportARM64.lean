import Requirements.ObservedARM64Equal
import Lean.Data.Json

def main : IO Unit := do
  let bytes := Libp2p.Observed.ARM64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("target", Lean.toJson "arm64"), ("bytes", Lean.toJson bytes)]).compress
