import Models.ShellAcceptPendingARM64WindowsSearch
import Requirements.ShellAddressARM64Equal
namespace Libp2p.ShellAcceptPending.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

structure Native (_b dest back : Word) (u : State) : Prop where
  pc : u.pc = dest
  live : u.status = .Running
  stack : u.sp.toNat % 16 = 0
  executable : u.mem.canExec u.pc 12 = true
  resume : u.readReg64 .lr = back

def sourceValue (s : State) (m : Memory) : ShellAddress.NativeValue :=
  let d := desc s
  ⟨m.read32 (d+128),m.read16 d,m.read16 (d+2),m.read32 (d+4),m.read64 (d+8),m.read64 (d+16)⟩

end Libp2p.ShellAcceptPending.ARM64.Windows
