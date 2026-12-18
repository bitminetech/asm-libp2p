import Models.ShellListenX86_64MacOSAccess
namespace Libp2p.ShellListen.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Encoded (b : Word) (q : Request) (u v : Cpu) :=
  ShellSockaddr.X86_64.Entry .macos (sockaddrPC b) u ∧ ShellSockaddr.X86_64.addressValue u = q.address ∧
  v.mem = ShellSockaddr.X86_64.referenceMemory .macos u ∧ ShellSockaddr.X86_64.Retires .macos (sockaddrPC b)
    (ShellSockaddr.X86_64.callTrace (sockaddrPC b) u) u v

end Libp2p.ShellListen.X86_64.MacOS
