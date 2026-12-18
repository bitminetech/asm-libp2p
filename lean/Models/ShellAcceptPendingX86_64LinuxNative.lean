import Models.ShellAcceptPendingX86_64LinuxSearch
import Requirements.ShellAddressX86_64Equal
namespace Libp2p.ShellAcceptPending.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)

structure Native (r : Rights) (b dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  stack : u.regs.rsp.toNat % 16 = 0
  executable : r.execute u.rip 2
  resume : u.rip+2 = back
  trap : ImageLoaded b u.mem ∧ image[190]? = some 0x0f ∧ image[191]? = some 0x05

structure AcceptNative (r : Rights) (b dest back : Word) (u : Cpu) : Prop where
  pc : u.rip = dest
  live : u.ms = none
  stack : u.regs.rsp.toNat % 16 = 0
  executable : r.execute u.rip 2
  resume : u.rip+2 = back
  trap : ImageLoaded b u.mem ∧ image[136]? = some 0x0f ∧ image[137]? = some 0x05

def sourceValue (s : Cpu) (m : Mem) : ShellAddress.NativeValue :=
  let d := desc s
  ⟨(m.readSize .d (d+128)).setWidth 32,(m.readSize .w d).setWidth 16,
    (m.readSize .w (d+2)).setWidth 16,(m.readSize .d (d+4)).setWidth 32,
    m.readSize .q (d+8),m.readSize .q (d+16)⟩

end Libp2p.ShellAcceptPending.X86_64.Linux
