import Requirements.ShellBindARM64LinuxEqual
import Requirements.ShellBindX86_64LinuxEqual
import Requirements.ShellBindARM64MacOSEqual
import Requirements.ShellBindX86_64MacOSEqual
import Requirements.ShellBindARM64WindowsEqual
import Requirements.ShellBindX86_64WindowsEqual
import Requirements.ShellBindRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellBind.ARM64.Linux.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellBind.X86_64.Linux.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellBind.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellBind.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellBind.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellBind.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellBind.RISCV64.requirements.image.map UInt8.toNat))])
