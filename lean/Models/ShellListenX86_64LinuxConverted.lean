import Models.ShellListenX86_64LinuxAccess
namespace Libp2p.ShellListen.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Converted (b : Word) (source : ShellAddress.NativeValue) (u v : Cpu) :=
  ShellAddress.X86_64.Entry .linux (addressPC b) u ∧ ShellAddress.X86_64.value u = source ∧
  ShellAddress.X86_64.Retires .linux (addressPC b)
    (ShellAddress.X86_64.callTrace .linux (addressPC b) u) u v

def translated (s : Cpu) (address : Option ShellSockaddr.AddressValue) (m : Mem) :=
  match address with
  | none => m
  | some a => ShellAddress.X86_64.encode m (result s+8) a

end Libp2p.ShellListen.X86_64.Linux
