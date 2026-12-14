import Requirements.ShellEventARM64Equal
import Requirements.ShellEventX86_64Equal
import Requirements.ShellEventRISCV64Equal
import Lean.Data.Json

open Lean Libp2p.ShellEvent

def artifact (code : List UInt8) (offsets : List Nat) : Json :=
  Json.mkObj [("bytes",toJson (code.map UInt8.toNat)),("offsets",toJson offsets)]

def main : IO Unit :=
  IO.println (Json.mkObj [
    ("arm64",artifact ARM64.requirements.image ((List.range Libp2p.ShellEvent.ARM64.words.length).map (4 * ·))),
    ("x86_64",artifact X86_64.requirements.image Libp2p.ShellEvent.X86_64.offsets),
    ("riscv64",artifact RISCV64.requirements.image (Libp2p.ShellEvent.RISCV64.sites.map (·.offset)))
  ]).compress
