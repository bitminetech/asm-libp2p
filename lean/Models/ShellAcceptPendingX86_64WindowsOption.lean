import Models.ShellAcceptPendingX86_64WindowsService
import Models.ShellAcceptPendingX86_64WindowsConverted
namespace Libp2p.ShellAcceptPending.X86_64.Windows
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Region Observation)


structure OptionReady (r : Rights) (b : Word) (s : Cpu) (fd : Word) (u : Cpu) : Prop where
  native : Native r b (api b) (resume b) u
  enabled : u.mem.readSize .q (frame s+200) = 1
  readable : r.read (frame s+200) 8
  socket : u.regs.rcx = fd
  level : u.regs.rdx = 6
  name : u.regs.r8 = 1
  value : u.regs.r9 = frame s+200

  size : u.mem.readSize .q (u.regs.rsp+40) = 4
  sizeR : r.read (u.regs.rsp+40) 8

structure OptionReply (_q : Request) (u v : Cpu) : Prop where
  live : v.ms = none
  resume : v.rip = ret u
  stack : v.regs.rsp = u.regs.rsp+8
  keep : Kept u v
  changes : ∀ x, ¬Region (u.regs.rsp+8) 32 x → v.mem.read x = u.mem.read x

end Libp2p.ShellAcceptPending.X86_64.Windows
