import Requirements.ShellClockARM64LinuxEqual
import Requirements.ShellClockX86_64LinuxEqual
import Requirements.ShellClockARM64MacOSEqual
import Requirements.ShellClockX86_64MacOSEqual
import Requirements.ShellClockARM64WindowsEqual
import Requirements.ShellClockX86_64WindowsEqual
import Requirements.ShellClockRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellClock.ARM64.Linux.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellClock.X86_64.Linux.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellClock.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellClock.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellClock.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellClock.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellClock.RISCV64.requirements.image.map UInt8.toNat))])
