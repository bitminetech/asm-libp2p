import Requirements.ShellInitARM64POSIXEqual
import Requirements.ShellInitX86_64POSIXEqual
import Requirements.ShellInitARM64WindowsEqual
import Requirements.ShellInitX86_64WindowsEqual
import Requirements.ShellInitRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellInit.ARM64.POSIX.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellInit.X86_64.POSIX.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellInit.ARM64.POSIX.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellInit.X86_64.POSIX.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellInit.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellInit.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellInit.RISCV64.requirements.image.map UInt8.toNat))])
