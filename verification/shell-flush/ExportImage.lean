import Requirements.ShellFlushARM64LinuxEqual
import Requirements.ShellFlushX86_64LinuxEqual
import Requirements.ShellFlushARM64MacOSEqual
import Requirements.ShellFlushX86_64MacOSEqual
import Requirements.ShellFlushARM64WindowsEqual
import Requirements.ShellFlushX86_64WindowsEqual
import Requirements.ShellFlushRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellFlush.ARM64.Linux.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellFlush.X86_64.Linux.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellFlush.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellFlush.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellFlush.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellFlush.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellFlush.RISCV64.requirements.image.map UInt8.toNat))])
