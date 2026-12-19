import Requirements.OnDialFailedRISCV64Execution
noncomputable section

namespace Libp2p.OnDialFailed.RISCV64
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM


def SearchPair (c : Call) (p : Mapping) (a b : Checkpoint) :=
  Conn.RISCV64.trace c.lookup p a.1 =
  Conn.RISCV64.trace c.lookup p b.1

def ReleasePair (c : Call) (p : Mapping) (a b : Checkpoint) :=
  ConnFree.RISCV64.Run (c.drop c.a.q.free) p a.1 a.2 ∧
  ConnFree.RISCV64.Run (c.drop c.a.q.free) p b.1 b.2

def PhasePair (c : Call) (p : Mapping) : Option Nested → Option Nested → Prop
  | none,none => True
  | some (_,x,_),some (_,y,_) => ConnTeardown.RISCV64.SameTrace (c.inner c.a.q.close) p x y
  | _,_ => False

def FreePair (c : Call) (p : Mapping) : Option Checkpoint → Option Checkpoint → Prop
  | none,none => True
  | some a,some b => ReleasePair c p a b
  | _,_ => False

def SameTrace (c : Call) (p : Mapping) (x y : Report) :=
  SearchPair c p x.search y.search ∧ PhasePair c p x.teardown y.teardown ∧
    FreePair c p x.release y.release

def PublicTraceClaim : Prop := ∀ c p s t, Entry c p s → Entry c p t →
  ∃ xs ys u v, Execution c p s xs u ∧ Execution c p t ys v ∧ SameTrace c p xs ys

end Libp2p.OnDialFailed.RISCV64
