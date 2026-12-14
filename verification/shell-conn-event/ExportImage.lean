import Requirements.ShellConnEventARM64Equal
import Requirements.ShellConnEventX86_64Equal
import Requirements.ShellConnEventRISCV64Equal
import Lean.Data.Json

open Lean Libp2p.ShellConnEvent

def artifact (code : List UInt8) (offsets : List Nat) : Json :=
  Json.mkObj [("bytes",toJson (code.map UInt8.toNat)),("offsets",toJson offsets)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64",artifact ARM64.requirements.image ((List.range Libp2p.ShellConnEvent.ARM64.words.length).map (4 * ·))),
    ("x86_64",artifact X86_64.requirements.image Libp2p.ShellConnEvent.X86_64.offsets),
    ("riscv64",artifact RISCV64.requirements.image (Libp2p.ShellConnEvent.RISCV64.sites.map (·.offset)))
  ]).compress
