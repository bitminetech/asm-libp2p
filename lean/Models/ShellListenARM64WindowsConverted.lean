import Models.ShellListenARM64WindowsAccess
namespace Libp2p.ShellListen.ARM64.Windows
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Converted (b : Word) (source : ShellAddress.NativeValue) (u v : State) :=
  ShellAddress.ARM64.Entry .windows (addressPC b) u ∧ ShellAddress.ARM64.value u = source ∧
  ShellAddress.ARM64.Retires .windows (ShellAddress.ARM64.program .windows (addressPC b))
    (ShellAddress.ARM64.callTrace .windows (addressPC b) u) u v

def translated (s : State) (address : Option ShellSockaddr.AddressValue) (m : Memory) :=
  match address with
  | none => m
  | some a => ShellAddress.ARM64.encode m (result s+8) a

end Libp2p.ShellListen.ARM64.Windows
