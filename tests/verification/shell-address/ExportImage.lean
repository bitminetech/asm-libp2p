import Requirements.ShellAddressARM64Equal
import Requirements.ShellAddressX86_64Equal
import Requirements.ShellAddressRISCV64Equal
import Lean.Data.Json

open Libp2p.ShellAddress
open Libp2p.ShellSockaddr (Layout)

private def emit (target layout : String) (bytes : List UInt8) (widths : List Nat) : IO Unit := do
  let data := Lean.Json.mkObj [("target", Lean.toJson target), ("layout", Lean.toJson layout),
    ("bytes", Lean.toJson (bytes.map UInt8.toNat)), ("widths", Lean.toJson widths)]
  IO.println data.compress

def main (args : List String) : IO Unit := do
  let [arch, system] := args | throw (IO.userError "expected architecture and operating system")
  let layout : Layout ← match system with
    | "linux" => pure Layout.linux
    | "macos" => pure Layout.macos
    | "windows" => pure Layout.windows
    | _ => throw (IO.userError "unknown operating system")
  match arch, layout with
  | "arm64", _ => emit arch system (ARM64.requirements layout).image (List.replicate (ARM64.words layout).length 4)
  | "x86_64", _ => emit arch system (X86_64.requirements layout).image ((X86_64.instructions layout).map X86.Instr.len)
  | "riscv64", .linux => emit arch system RISCV64.requirements.image (RISCV64.sites.map (fun (site : RISCV64.Site) => site.encoding.width))
  | _, _ => throw (IO.userError "unsupported architecture and operating system")
