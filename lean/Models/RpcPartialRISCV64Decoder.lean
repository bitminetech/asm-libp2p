import Models.RpcPartialCursor
import Models.RpcPartialRISCV64Sites
noncomputable section

namespace Libp2p.RpcPartial.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def Call.io (c : Call) := c.frame+144

def Call.scan (c : Call) (n : Nat) : PbNext.RISCV64.Call :=
  ⟨c.nextField,c.a.chunk n,c.io,c.frame,c.nextFieldRet,current c.a.q n⟩

def ScanEnvironment (c : Call) (p : Mapping) (s : Machine) :=
  ∀ n, n ≤ c.a.q.bytes.length → ∀ t : Machine, Stable p s t → Same c p s t →
    t.regs.get? .PC = some c.nextField → t.regs.get? .x2 = some c.frame →
    t.regs.get? .x1 = some (c.nextFieldRet) →
    t.regs.get? .x10 = some (c.a.chunk n) → t.regs.get? .x11 = some (c.io) →
    PbNext.Valid (current c.a.q n) →
    PbNext.Inputs (p.view t).byteAt (loadWord p t) (c.a.chunk n) c.io (current c.a.q n) →
    PbNext.RISCV64.Boundary (c.scan n) p t

structure ScanRun (c : Call) (p : Mapping) (pos : Nat) (t u : Machine) (xs : List PbNext.Label) : Prop where
  entry : PbNext.RISCV64.Boundary (c.scan pos) p t
  schedule : PbNext.Schedule (current c.a.q pos) xs
  ran : PbNext.RISCV64.Run (c.scan pos) p t u
  steps : PbNext.RISCV64.Segment c.nextField (c.nextFieldRet) t (PbNext.RISCV64.events (c.scan pos) xs) u

def parserTrace (c : Call) (pos : Nat) (xs : List PbNext.Label) := PbNext.RISCV64.events (c.scan pos) xs

end Libp2p.RpcPartial.RISCV64
