import Models.ShellListenARM64MacOSAccess
namespace Libp2p.ShellListen.ARM64.MacOS
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Encoded (b : Word) (q : Request) (u v : State) :=
  ShellSockaddr.ARM64.Entry .macos (sockaddrPC b) u ∧ ShellSockaddr.ARM64.addressValue u = q.address ∧
  v.mem = ShellSockaddr.ARM64.referenceMemory .macos u ∧ ShellSockaddr.ARM64.Retires .macos (ShellSockaddr.ARM64.program .macos (sockaddrPC b))
    (ShellSockaddr.ARM64.callTrace (sockaddrPC b) u) u v

end Libp2p.ShellListen.ARM64.MacOS
