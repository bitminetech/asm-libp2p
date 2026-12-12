import Proofs.Baseline
import Models.OnAppScoreARM64
import Models.OnAppScoreX86_64
import Models.OnAppScoreRISCV64
import Lean.Data.Json

open Lean Libp2p

@[reducible] private def arm : OnAppScore.ARM64.Placement := ⟨-0xd0, by decide +kernel⟩
@[reducible] private def x86 : OnAppScore.X86_64.Placement := ⟨-0xc0, by decide +kernel⟩
@[reducible] private def rv : OnAppScore.RISCV64.Placement := ⟨-0xc0, by decide +kernel⟩

private def image (bytes : List UInt8) (calleeDelta : Int) (callOffset : Nat) : Json :=
  Json.mkObj [("wrapper", toJson (bytes.map UInt8.toNat)),
    ("template_delta", toJson calleeDelta), ("call_offset", toJson callOffset)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64", image (Discv5.Baseline.arm64Image (@OnAppScore.ARM64.words arm)) (-0xd0) 16),
    ("x86_64", image (@OnAppScore.X86_64.image x86) (-0xc0) 19),
    ("riscv64", image ((@OnAppScore.RISCV64.image rv).map UInt8.ofBitVec) (-0xc0) 10)
  ]).compress
