import Models.CtlPruneX86_64Walk

namespace Libp2p.CtlPrune.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

abbrev LeaveTrace := List Observation

structure LeaveRun (rights : Rights) (c : Call) (i : Nat) (t u : Cpu) (xs : LeaveTrace) : Prop where
  entry : MeshRemove.X86_64.Boundary rights c.remove t (c.a.q.row i).mesh
  ran : MeshRemove.X86_64.Execution rights c.remove t u (c.a.q.row i).mesh
  events : xs = MeshRemove.X86_64.events c.remove t (c.a.q.row i).mesh
  stack : t.regs.rsp = c.frame-8
  link : ret t = c.base+409
  cell : t.regs.rdi = c.a.cell i
  topic : t.regs.rsi = c.a.topic i
  clock : t.regs.rdx = c.a.request+32
  scoring : t.regs.rcx = c.a.request+40

def leaveCost (_c : Call) (_i : Nat) (xs : LeaveTrace) := xs.length

end Libp2p.CtlPrune.X86_64
