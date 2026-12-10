import Requirements.ShellRoomARM64Equal
import Requirements.ShellRoomX86_64Equal
import Requirements.ShellRoomRISCV64Equal
import Lean.Data.Json

open Libp2p.ShellRoom

private def emit (target : String) (bytes : List UInt8) (widths : List Nat) : IO Unit := do
  let data := Lean.Json.mkObj [("target", Lean.toJson target),
    ("bytes", Lean.toJson (bytes.map UInt8.toNat)), ("widths", Lean.toJson widths)]
  IO.println data.compress

def main (args : List String) : IO Unit := do
  let [arch] := args | throw (IO.userError "expected one architecture")
  match arch with
  | "arm64" => emit arch ARM64.requirements.image (List.replicate ARM64.words.length 4)
  | "x86_64" => emit arch X86_64.requirements.image (X86_64.instructions.map (·.len))
  | "riscv64" => emit arch RISCV64.requirements.image (RISCV64.sites.map (fun site => site.encoding.width))
  | _ => throw (IO.userError "expected architecture arm64, x86_64 or riscv64")
