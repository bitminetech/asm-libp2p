import Requirements.ShellCloseARM64LinuxEqual
import Requirements.ShellCloseX86_64LinuxEqual
import Requirements.ShellCloseARM64MacOSEqual
import Requirements.ShellCloseX86_64MacOSEqual
import Requirements.ShellCloseARM64WindowsEqual
import Requirements.ShellCloseX86_64WindowsEqual
import Requirements.ShellCloseRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellClose.ARM64.Linux.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellClose.X86_64.Linux.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellClose.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellClose.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellClose.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellClose.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellClose.RISCV64.requirements.image.map UInt8.toNat))])
