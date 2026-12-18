import Requirements.ShellUdpReadARM64LinuxEqual
import Requirements.ShellUdpReadX86_64LinuxEqual
import Requirements.ShellUdpReadARM64MacOSEqual
import Requirements.ShellUdpReadX86_64MacOSEqual
import Requirements.ShellUdpReadARM64WindowsEqual
import Requirements.ShellUdpReadX86_64WindowsEqual
import Requirements.ShellUdpReadRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellUdpRead.ARM64.Linux.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellUdpRead.X86_64.Linux.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellUdpRead.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellUdpRead.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellUdpRead.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellUdpRead.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellUdpRead.RISCV64.requirements.image.map UInt8.toNat))])
