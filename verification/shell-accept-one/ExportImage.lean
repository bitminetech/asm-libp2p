import Requirements.ShellAcceptOneARM64MacOSEqual
import Requirements.ShellAcceptOneARM64WindowsEqual
import Requirements.ShellAcceptOneX86_64MacOSEqual
import Requirements.ShellAcceptOneX86_64WindowsEqual
import Lean.Data.Json

open Libp2p Lean

def main : IO Unit := do
  IO.println (Json.mkObj [
    ("macos-arm64",toJson (ShellAcceptOne.ARM64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-arm64",toJson (ShellAcceptOne.ARM64.Windows.requirements.image.map UInt8.toNat)),
    ("arm64-prepare",toJson (ShellPrepare.ARM64.requirements.image.map UInt8.toNat)),
    ("arm64-fcntl",toJson (ShellFcntl.ARM64.requirements.image.map UInt8.toNat)),
    ("arm64-nonblock",toJson (ShellNonblock.ARM64.requirements.image.map UInt8.toNat)),
    ("macos-x86_64",toJson (ShellAcceptOne.X86_64.MacOS.requirements.image.map UInt8.toNat)),
    ("windows-x86_64",toJson (ShellAcceptOne.X86_64.Windows.requirements.image.map UInt8.toNat)),
    ("x86_64-prepare",toJson (ShellPrepare.X86_64.requirements.image.map UInt8.toNat)),
    ("x86_64-fcntl",toJson (ShellFcntl.X86_64.requirements.image.map UInt8.toNat)),
    ("x86_64-nonblock",toJson (ShellNonblock.X86_64.requirements.image.map UInt8.toNat))])
