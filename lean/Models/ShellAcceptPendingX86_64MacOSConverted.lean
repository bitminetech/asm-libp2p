import Models.ShellAcceptPendingX86_64MacOSAccess
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


def Converted (b : Word) (source : ShellAddress.NativeValue) (u v : Cpu) :=
  ShellAddress.X86_64.Entry .macos (addressBase b) u ∧ ShellAddress.X86_64.value u = source ∧
  ShellAddress.X86_64.Retires .macos (addressBase b)
    (ShellAddress.X86_64.callTrace .macos (addressBase b) u) u v

def translated (s : Cpu) (p : Request) (address : Option ShellSockaddr.AddressValue) (m : Mem) :=
  match address with
  | none => m
  | some a => ShellAddress.X86_64.encode m (events s+word p.cursor+24) a

end Libp2p.ShellAcceptPending.X86_64.MacOS
