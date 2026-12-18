import Models.ShellBindARM64LinuxAccess
namespace Libp2p.ShellBind.ARM64.Linux
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


def Converted (b : Word) (source : ShellAddress.NativeValue) (u v : State) :=
  ShellAddress.ARM64.Entry .linux (addressPC b) u ∧ ShellAddress.ARM64.value u = source ∧
  ShellAddress.ARM64.Retires .linux (ShellAddress.ARM64.program .linux (addressPC b))
    (ShellAddress.ARM64.callTrace .linux (addressPC b) u) u v

def translated (s : State) (address : Option ShellSockaddr.AddressValue) (m : Memory) :=
  match address with
  | none => m
  | some a => ShellAddress.ARM64.encode m (result s+16) a

end Libp2p.ShellBind.ARM64.Linux
