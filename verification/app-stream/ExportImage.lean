import Proofs.Baseline
import Requirements.AppStreamARM64Equal
import Requirements.AppStreamX86_64Equal
import Requirements.AppStreamRISCV64Equal
import Models.SlotARM64
import Models.SlotX86_64
import Models.SlotRISCV64
import Lean.Data.Json

open Lean Libp2p

private def image (bytes : List UInt8) (call : Option (Nat × String × Int)) : Json :=
  Json.mkObj <| [("bytes", toJson (bytes.map UInt8.toNat))] ++ match call with
    | none => []
    | some (offset, symbol, delta) =>
      [("call", .arr #[toJson offset, toJson symbol, toJson delta])]

private def chain (app stream slot : List UInt8) (delta : Int) (call : Nat) (nestedCall : Nat) (nestedDelta : Int) :
    Json := Json.mkObj [
  ("libp2p_app_stream", image app (some (call, "libp2p_stream", delta))),
  ("libp2p_stream", image stream (some (nestedCall, "libp2p_slot", nestedDelta))),
  ("libp2p_slot", image slot none)]

def main : IO Unit := do
  let arm := Discv5.Baseline.arm64Image
  let bits := List.map UInt8.ofBitVec
  IO.println (Json.mkObj [
    ("arm64", chain AppStream.ARM64.requirements.image
      (arm (@Stream.ARM64.words AppStream.ARM64.fixedStream)) (arm Slot.ARM64.words)
      AppStream.ARM64.fixedPlacement.delta.toInt 16 40 AppStream.ARM64.fixedStream.delta.toInt),
    ("x86_64", chain AppStream.X86_64.requirements.image
      (@Stream.X86_64.image AppStream.X86_64.fixedStream) Slot.X86_64.image
      AppStream.X86_64.fixedPlacement.delta.toInt 19 48 AppStream.X86_64.fixedStream.delta.toInt),
    ("riscv64", chain AppStream.RISCV64.requirements.image
      (bits (@Stream.RISCV64.image AppStream.RISCV64.fixedStream)) (bits Slot.RISCV64.image)
      AppStream.RISCV64.fixedPlacement.delta.toInt 10 28 AppStream.RISCV64.fixedStream.delta.toInt)
  ]).compress
