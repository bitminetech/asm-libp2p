import Requirements.ShellPollSetARM64Equal
import Requirements.ShellPollSetX86_64Equal
import Requirements.ShellPollSetRISCV64Equal
import Lean.Data.Json

open Libp2p.ShellPollSet

private def emit (target layout : String) (bytes : List UInt8) (widths : List Nat) : IO Unit := do
  let data := Lean.Json.mkObj [("target", Lean.toJson target), ("layout", Lean.toJson layout),
    ("bytes", Lean.toJson (bytes.map UInt8.toNat)), ("widths", Lean.toJson widths)]
  IO.println data.compress

def main (args : List String) : IO Unit := do
  let [arch, name] := args | throw (IO.userError "expected architecture and layout")
  let layout ← match name with
    | "posix" => pure Libp2p.ShellPollEvents.Layout.posix
    | "windows" => pure Libp2p.ShellPollEvents.Layout.windows
    | _ => throw (IO.userError "expected posix or windows layout")
  match arch with
  | "arm64" =>
    emit arch name (ARM64.requirements layout).image (List.replicate (ARM64.words layout).length 4)
  | "x86_64" =>
    emit arch name (X86_64.requirements layout).image ((X86_64.instructions layout).map (·.len))
  | "riscv64" =>
    if layout = .posix then
      emit arch name RISCV64.requirements.image (RISCV64.sites.map (fun site => site.encoding.width))
    else throw (IO.userError "RISC-V uses the POSIX poll layout")
  | _ => throw (IO.userError "expected architecture arm64, x86_64 or riscv64")
