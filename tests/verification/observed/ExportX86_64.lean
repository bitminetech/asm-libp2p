import Requirements.ObservedX86_64Equal
import Lean.Data.Json

def main : IO Unit := do
  let bytes := Libp2p.Observed.X86_64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("target", Lean.toJson "x86_64"), ("bytes", Lean.toJson bytes)]).compress
