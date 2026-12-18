import Requirements.ShellListenARM64LinuxEqual
import Requirements.ShellListenX86_64LinuxEqual
import Requirements.ShellListenARM64MacOSEqual
import Requirements.ShellListenX86_64MacOSEqual
import Requirements.ShellListenARM64WindowsEqual
import Requirements.ShellListenX86_64WindowsEqual
import Requirements.ShellListenRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellListen.ARM64.Linux.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellListen.X86_64.Linux.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellListen.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellListen.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellListen.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellListen.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellListen.RISCV64.requirements.image.map UInt8.toNat))])
