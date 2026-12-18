import Models.ShellListenX86_64WindowsAccess
namespace Libp2p.ShellListen.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Converted (b : Word) (source : ShellAddress.NativeValue) (u v : Cpu) :=
  ShellAddress.X86_64.Entry .windows (addressPC b) u ∧ ShellAddress.X86_64.value u = source ∧
  ShellAddress.X86_64.Retires .windows (addressPC b)
    (ShellAddress.X86_64.callTrace .windows (addressPC b) u) u v

def translated (s : Cpu) (address : Option ShellSockaddr.AddressValue) (m : Mem) :=
  match address with
  | none => m
  | some a => ShellAddress.X86_64.encode m (result s+8) a

end Libp2p.ShellListen.X86_64.Windows
