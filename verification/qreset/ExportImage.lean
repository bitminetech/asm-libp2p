import Models.QResetARM64
import Models.QResetX86_64
import Models.QResetRISCV64
import Models.QEventARM64
import Models.QEventX86_64
import Models.QEventRISCV64
import Proofs.Baseline
import Lean.Data.Json

open Libp2p.QReset Lean

def main : IO Unit := do
  letI : X86_64.Placement := ⟨-208, by decide +kernel⟩
  letI : RISCV64.Placement := ⟨-176, by decide +kernel⟩
  let arm := Discv5.Baseline.arm64Image ARM64.words
  let leafARM := Discv5.Baseline.arm64Image Libp2p.QEvent.ARM64.words
  let bits := fun image : List (BitVec 8) => image.map (UInt8.ofNat ∘ BitVec.toNat)
  let image := fun reset reserve : List UInt8 =>
    Lean.Json.mkObj [("reset", toJson (reset.map UInt8.toNat)),
                     ("reserve", toJson (reserve.map UInt8.toNat))]
  IO.println (Lean.Json.mkObj [
    ("arm64", image arm leafARM),
    ("x86_64", image X86_64.image Libp2p.QEvent.X86_64.image),
    ("riscv64", image (bits RISCV64.image) (bits Libp2p.QEvent.RISCV64.image))]).compress
