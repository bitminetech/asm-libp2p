import Requirements.ShellSizeARM64Equal
import Requirements.ShellSizeX86_64Equal
import Lean.Data.Json

private def export (target : String) (bytes : List UInt8) (widths : List Nat) : IO Unit := do
  let data := Lean.Json.mkObj [("target", Lean.toJson target), ("bytes", Lean.toJson (bytes.map UInt8.toNat)),
    ("widths", Lean.toJson widths)]
  IO.println data.compress

def main (args : List String) : IO Unit :=
  match args with
  | ["arm64"] => export "arm64" Libp2p.ShellSize.ARM64.requirements.image
      (List.replicate Libp2p.ShellSize.ARM64.words.length 4)
  | ["x86_64"] => export "x86_64" Libp2p.ShellSize.X86_64.requirements.image
      (Libp2p.ShellSize.X86_64.instructions.map (·.len))
  | _ => throw (IO.userError "expected architecture arm64 or x86_64")
