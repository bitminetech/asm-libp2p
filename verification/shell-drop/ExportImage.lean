import Requirements.ShellDropARM64LinuxEqual
import Requirements.ShellDropX86_64LinuxEqual
import Requirements.ShellDropARM64MacOSEqual
import Requirements.ShellDropX86_64MacOSEqual
import Requirements.ShellDropARM64WindowsEqual
import Requirements.ShellDropX86_64WindowsEqual
import Requirements.ShellDropRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellDrop.ARM64.Linux.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellDrop.X86_64.Linux.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellDrop.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellDrop.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellDrop.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellDrop.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellDrop.RISCV64.requirements.image.map UInt8.toNat))])
