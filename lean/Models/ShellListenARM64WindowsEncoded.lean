import Models.ShellListenARM64WindowsAccess
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Encoded (b : Word) (q : Request) (u v : State) :=
  ShellSockaddr.ARM64.Entry .windows (sockaddrPC b) u ∧ ShellSockaddr.ARM64.addressValue u = q.address ∧
  v.mem = ShellSockaddr.ARM64.referenceMemory .windows u ∧ ShellSockaddr.ARM64.Retires .windows (ShellSockaddr.ARM64.program .windows (sockaddrPC b))
    (ShellSockaddr.ARM64.callTrace (sockaddrPC b) u) u v

end Libp2p.ShellListen.ARM64.Windows
