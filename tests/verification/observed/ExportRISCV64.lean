import Requirements.ObservedRISCV64Equal
import Lean.Data.Json

def main : IO Unit := do
  let bytes := Libp2p.Observed.RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("target", Lean.toJson "riscv64"), ("bytes", Lean.toJson bytes)]).compress
