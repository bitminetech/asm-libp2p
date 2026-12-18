import Models.ShellAcceptPendingX86_64MacOSService
import Models.ShellAcceptPendingX86_64MacOSConverted
namespace Libp2p.ShellAcceptPending.X86_64.MacOS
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
  value : u.regs.rcx = frame s+200
  size : u.regs.r8 = 4

structure OptionReply (q : Request) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ x, ¬Region q.errnoCell 4 x → v.mem.read x = u.mem.read x

end Libp2p.ShellAcceptPending.X86_64.MacOS
