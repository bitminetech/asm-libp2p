import Models.DecayImage
import Lean.Data.Json

open Lean Libp2p.Decay

def main : IO Unit :=
  let asJson := fun (image : List UInt8) => toJson (image.map UInt8.toNat)
  IO.println (Json.mkObj [("arm64", asJson ARM64.image), ("x86_64", asJson X86_64.image),
    ("riscv64", asJson RISCV64.image)]).compress
