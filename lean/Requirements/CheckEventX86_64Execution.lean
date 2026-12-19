import Requirements.CheckEventX86_64ABI

namespace Libp2p.CheckEvent.X86_64
open X86
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)

set_option maxRecDepth 100000
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false


def childEvents (c : Call) := CheckAddr.X86_64.path.map (CheckAddr.X86_64.eventAt c.addr (c.a.input+24) (c.frame-8))

structure CallRun (r : Rights) (c : Call) (t u : Cpu) : Prop where
  entry : CheckAddr.X86_64.Entry c.addr t
  trace : CheckAddr.X86_64.callTrace c.addr t = childEvents c
  run : CheckAddr.X86_64.Run c.addr t u
  steps : CheckAddr.X86_64.Runs c.addr 10 t u
  executable : ∀ n : Nat, n < 30 → r.execute (c.addr+word n) 1
  reads : r.read (c.a.input+24) 8 ∧ r.read (c.a.input+32) 8 ∧ r.read (c.frame-8) 8

def Entry (r : Rights) (c : Call) (s : Cpu) := Boundary r c s

def Ending (r : Rights) (c : Call) (t u : Cpu) : Verdict → Prop
  | .reject => Segment r c.base t (invalidEvents c) u
  | .accept => Segment r c.base t (acceptEvents c) u
  | .checkAddress => ∃ y, Segment r c.base t (delegateEvents c) y ∧ CallRun r c y u

def Execution (r : Rights) (c : Call) (s : Cpu) (xs : List Gate) (u : Cpu) :=
  Walk c.a.q .g0 xs (finish (validate c.a.q)) ∧
  ∃ x t z, Segment r c.base s (setupEvents c) x ∧
    Segment r c.base x (xs.flatMap (events c)) t ∧ Ending r c t z (validate c.a.q) ∧
    Segment r c.base z (cleanupEvents c) u

def closingCost (c : Call) : Verdict → Nat
  | .reject => (invalidEvents c).length
  | .accept => (acceptEvents c).length
  | .checkAddress => (delegateEvents c).length + (childEvents c).length

def Bounded (c : Call) (xs : List Gate) :=
  (setupEvents c).length + (xs.flatMap (events c)).length +
    closingCost c (validate c.a.q) + (cleanupEvents c).length ≤ 9049

def Good (c : Call) (s u : Cpu) :=
  u.regs.rax = (status c.a.q) ∧ ABI c s u ∧ Same c s u.mem

end Libp2p.CheckEvent.X86_64
