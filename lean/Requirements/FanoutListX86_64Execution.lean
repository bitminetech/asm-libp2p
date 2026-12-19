import Requirements.FanoutListX86_64Closing

namespace Libp2p.FanoutList.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open Crypto.X86_64 (byteView byteView_read64 byteView_read32 byteView_write64)

structure Checkpoints where
  entered : Cpu
  collect : Cpu
  collected : Cpu
  draw : Cpu
  drawn : Cpu
  start : Cpu
  done : Cpu
  ready : Cpu
  report : Cpu
  reported : Cpu

def Placed (c : Call) (t : Cpu) :=
  t.regs.rdi = c.a.peers ∧
  t.regs.rsi = c.a.column ∧
  t.regs.rdx = c.a.transfer ∧
  t.regs.rcx = c.a.list ∧
  t.regs.rsp = c.frame-8

def Fill (rights : Rights) (c : Call) (d : Checkpoints) :=
  if c.a.q.previous = 0 then
    Segment rights c.base d.entered (chooseEvents c) d.collect ∧
    ScanRun rights c (c.base+90) (initial c.a.q) d.collect d.collected ∧
    Segment rights c.base d.collected (setupEvents c) d.draw ∧
    DrawRun c d.draw d.drawn ∧
    Segment rights c.base d.drawn (drawEvents c) d.start ∧
    Segment rights c.base d.start (walkEvents c (limit c.a.q)) d.done ∧
    Segment rights c.base d.done (stopEvents c) d.ready
  else d.ready = d.entered

def Execution (rights : Rights) (c : Call) (s : Cpu) (d : Checkpoints) (u : Cpu) :=
  Segment rights c.base s (leadEvents c) d.entered ∧ Fill rights c d ∧
  Segment rights c.base d.ready (publishEvents c) d.report ∧
  ScanRun rights c (c.base+254) (finalScan c.a.q) d.report d.reported ∧
  Segment rights c.base d.reported (restoreEvents c) u

def Nested (c : Call) (d : Checkpoints) :=
  Placed c d.report ∧ (c.a.q.previous = 0 → Placed c d.collect)

def Value (c : Call) (u : Cpu) := u.regs.rax = 0 ∧
  Output c.a (byteView u.mem).read64 (byteView u.mem).read32

def Good (c : Call) (s : Cpu) (d : Checkpoints) (u : Cpu) :=
  Value c u ∧ ABI s u ∧ Same c s u.mem ∧ Nested c d

end Libp2p.FanoutList.X86_64
