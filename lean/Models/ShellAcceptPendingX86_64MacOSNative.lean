import Models.ShellAcceptPendingX86_64MacOSSearch
import Requirements.ShellAddressX86_64Equal
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

structure Native (r : Rights) (_b dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  stack : u.regs.rsp.toNat % 16 = 8
  executable : r.execute u.rip 5
  resume : ret u = back
  returnRead : r.read u.regs.rsp 8
  extent : u.regs.rsp.toNat + 8 ≤ 2^64


def sourceValue (s : Cpu) (m : Mem) : ShellAddress.NativeValue :=
  let d := desc s
  ⟨(m.readSize .d (d+128)).setWidth 32,(m.readSize .w d).setWidth 16,
    (m.readSize .w (d+2)).setWidth 16,(m.readSize .d (d+4)).setWidth 32,
    m.readSize .q (d+8),m.readSize .q (d+16)⟩

end Libp2p.ShellAcceptPending.X86_64.MacOS
