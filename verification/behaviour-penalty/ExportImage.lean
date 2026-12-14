import Lean.Data.Json
import Models.BehaviourPenaltyARM64
import Models.BehaviourPenaltyX86_64
import Models.BehaviourPenaltyRISCV64

open Lean Libp2p.BehaviourPenalty

def main : IO Unit :=
  IO.println <| Json.compress <| Json.mkObj
    [("arm64", toJson (ARM64.image.map BitVec.toNat)),
     ("x86_64", toJson (X86_64.image.map BitVec.toNat)),
     ("riscv64", toJson (RISCV64.image.map BitVec.toNat))]
