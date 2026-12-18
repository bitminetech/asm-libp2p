import Models.ShellAcceptPendingX86_64LinuxService
import Models.ShellAcceptPendingX86_64LinuxConverted
namespace Libp2p.ShellAcceptPending.X86_64.Linux
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


structure OptionReady (r : Rights) (b : Word) (s : Cpu) (fd : Word) (u : Cpu) : Prop where
  native : Native r b (api b) (resume b) u
  enabled : u.mem.readSize .q (frame s+200) = 1
  readable : r.read (frame s+200) 8
  socket : u.regs.rdi = fd
  level : u.regs.rsi = 6
  name : u.regs.rdx = 1
  value : u.regs.r10 = frame s+200
  size : u.regs.r8 = 4
  number : u.regs.rax = 54

structure OptionReply (_q : Request) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = u.rip + 2
  stack : v.regs.rsp = u.regs.rsp
  keep : Kept u v
  changes : ∀ x, v.mem.read x = u.mem.read x

end Libp2p.ShellAcceptPending.X86_64.Linux
