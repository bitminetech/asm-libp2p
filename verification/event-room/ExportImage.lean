import Models.EventRoomImage
import Lean.Data.Json

open Lean Libp2p.EventRoom

def main : IO Unit :=
  let asJson := fun (image : List UInt8) => toJson (image.map UInt8.toNat)
  IO.println (Json.mkObj [("arm64", asJson armImage), ("x86_64", asJson x86Image),
    ("riscv64", asJson riscvImage)]).compress
