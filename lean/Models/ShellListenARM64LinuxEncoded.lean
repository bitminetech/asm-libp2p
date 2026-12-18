import Models.ShellListenARM64LinuxAccess
namespace Libp2p.ShellListen.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Encoded (b : Word) (q : Request) (u v : State) :=
  ShellSockaddr.ARM64.Entry .linux (sockaddrPC b) u ∧ ShellSockaddr.ARM64.addressValue u = q.address ∧
  v.mem = ShellSockaddr.ARM64.referenceMemory .linux u ∧ ShellSockaddr.ARM64.Retires .linux (ShellSockaddr.ARM64.program .linux (sockaddrPC b))
    (ShellSockaddr.ARM64.callTrace (sockaddrPC b) u) u v

end Libp2p.ShellListen.ARM64.Linux
