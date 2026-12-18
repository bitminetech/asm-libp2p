import Models.ShellAcceptPendingARM64MacOSAccess
namespace Libp2p.ShellAcceptPending.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Converted (b : Word) (source : ShellAddress.NativeValue) (u v : State) :=
  ShellAddress.ARM64.Entry .macos (addressBase b) u ∧ ShellAddress.ARM64.value u = source ∧
  ShellAddress.ARM64.Retires .macos (ShellAddress.ARM64.program .macos (addressBase b))
    (ShellAddress.ARM64.callTrace .macos (addressBase b) u) u v

def translated (s : State) (p : Request) (address : Option ShellSockaddr.AddressValue) (m : Memory) :=
  match address with
  | none => m
  | some a => ShellAddress.ARM64.encode m (events s+word p.cursor+24) a

end Libp2p.ShellAcceptPending.ARM64.MacOS
