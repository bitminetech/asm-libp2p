import Models.PeerScoreX86_64Calls
namespace Libp2p.PeerScore.X86_64
open X86

structure Restored (c : Call) (s u : Cpu) : Prop where
  status : u.regs.rax = 0
  live : u.ms = none
  pc : u.rip = c.caller
  stack : u.regs.rsp = c.stack+8
  preserved : kept s u
  rbx : u.regs.rbx = s.regs.rbx
  rbp : u.regs.rbp = s.regs.rbp
  r12 : u.regs.r12 = s.regs.r12
  r13 : u.regs.r13 = s.regs.r13
  r14 : u.regs.r14 = s.regs.r14
  r15 : u.regs.r15 = s.regs.r15

end Libp2p.PeerScore.X86_64
