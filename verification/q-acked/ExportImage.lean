import Models.QAckedARM64
import Models.QAckedX86_64
import Models.QAckedRISCV64
import Lean.Data.Json

open Lean Libp2p.QAcked

private instance : ARM64.Placement := ⟨56, by decide⟩
private instance : X86_64.Placement := ⟨46, by decide⟩
private instance : RISCV64.Placement := ⟨42, by decide⟩

def main : IO Unit :=
  let arm := ARM64.words.flatMap fun w => (List.range 4).map fun i => w.toNat / 256 ^ i % 256
  let x86 := X86_64.image.map UInt8.toNat
  let rv := RISCV64.image.map BitVec.toNat
  IO.println (Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv)]).compress
