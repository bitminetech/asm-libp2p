import Requirements.ShellAcceptPendingARM64LinuxEqual
import Requirements.ShellAcceptPendingX86_64LinuxEqual
import Requirements.ShellAcceptPendingARM64MacOSEqual
import Requirements.ShellAcceptPendingX86_64MacOSEqual
import Requirements.ShellAcceptPendingARM64WindowsEqual
import Requirements.ShellAcceptPendingX86_64WindowsEqual
import Requirements.ShellAcceptPendingRISCV64Equal
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("linux-arm64",toJson (ShellAcceptPending.ARM64.Linux.requirements.image.map UInt8.toNat)),
    ("linux-x86_64",toJson (ShellAcceptPending.X86_64.Linux.requirements.image.map UInt8.toNat)),
    ("macos-arm64",toJson (ShellAcceptPending.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellAcceptPending.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellAcceptPending.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellAcceptPending.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("linux-riscv64",toJson (ShellAcceptPending.RISCV64.requirements.image.map UInt8.toNat))])
