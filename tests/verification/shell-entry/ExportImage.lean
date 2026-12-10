import Requirements.ShellEntryARM64Equal
import Requirements.ShellEntryX86_64Equal
import Requirements.ShellEntryRISCV64Equal
import Lean.Data.Json

private def emit (target : String) (bytes : List UInt8) (widths : List Nat) : IO Unit := do
  let data := Lean.Json.mkObj [("target", Lean.toJson target), ("bytes", Lean.toJson (bytes.map UInt8.toNat)),
    ("widths", Lean.toJson widths)]
  IO.println data.compress

def main (args : List String) : IO Unit :=
  match args with
  | ["arm64"] => emit "arm64" Libp2p.ShellEntry.ARM64.requirements.image
      (List.replicate Libp2p.ShellEntry.ARM64.words.length 4)
  | ["x86_64"] => emit "x86_64" Libp2p.ShellEntry.X86_64.requirements.image
      (Libp2p.ShellEntry.X86_64.instructions.map (·.len))
  | ["riscv64"] => emit "riscv64" Libp2p.ShellEntry.RISCV64.requirements.image
      (Libp2p.ShellEntry.RISCV64.sites.map (fun site => site.encoding.width))
  | _ => throw (IO.userError "expected architecture arm64, x86_64 or riscv64")
