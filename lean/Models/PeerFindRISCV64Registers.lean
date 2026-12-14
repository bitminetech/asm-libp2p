import Requirements.PeerFindRISCV64Call

noncomputable section
namespace Libp2p.PeerFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Handle.RISCV64 (Machine)
open Copy.RISCV64 (Event DataAccess)

abbrev Index := Fin 66

inductive G where
  | x1 | x2 | x5 | x8 | x9 | x10 | x11 | x12 | x13 | x18 | x19 | x20 | x21 | x22 | x23 | x24 | x25 | x26 | x27
  deriving DecidableEq

def G.index : G → BitVec 5
  | .x1 => 1
  | .x2 => 2
  | .x5 => 5
  | .x8 => 8
  | .x9 => 9
  | .x10 => 10
  | .x11 => 11
  | .x12 => 12
  | .x13 => 13
  | .x18 => 18
  | .x19 => 19
  | .x20 => 20
  | .x21 => 21
  | .x22 => 22
  | .x23 => 23
  | .x24 => 24
  | .x25 => 25
  | .x26 => 26
  | .x27 => 27

def G.reg : G → Register
  | .x1 => .x1
  | .x2 => .x2
  | .x5 => .x5
  | .x8 => .x8
  | .x9 => .x9
  | .x10 => .x10
  | .x11 => .x11
  | .x12 => .x12
  | .x13 => .x13
  | .x18 => .x18
  | .x19 => .x19
  | .x20 => .x20
  | .x21 => .x21
  | .x22 => .x22
  | .x23 => .x23
  | .x24 => .x24
  | .x25 => .x25
  | .x26 => .x26
  | .x27 => .x27

def G.cast (r : G) : Address → RegisterType r.reg := by
  cases r <;> exact id

def G.get (r : G) (s : Machine) : Option Address :=
  match r with
  | .x1 => s.regs.get? .x1
  | .x2 => s.regs.get? .x2
  | .x5 => s.regs.get? .x5
  | .x8 => s.regs.get? .x8
  | .x9 => s.regs.get? .x9
  | .x10 => s.regs.get? .x10
  | .x11 => s.regs.get? .x11
  | .x12 => s.regs.get? .x12
  | .x13 => s.regs.get? .x13
  | .x18 => s.regs.get? .x18
  | .x19 => s.regs.get? .x19
  | .x20 => s.regs.get? .x20
  | .x21 => s.regs.get? .x21
  | .x22 => s.regs.get? .x22
  | .x23 => s.regs.get? .x23
  | .x24 => s.regs.get? .x24
  | .x25 => s.regs.get? .x25
  | .x26 => s.regs.get? .x26
  | .x27 => s.regs.get? .x27

def G.set (r : G) (s : Machine) (v : Address) : Machine :=
  put s r.reg (r.cast v)

def G.idx (r : G) : regidx := .Regidx r.index

def dataAt (s : Machine) (i : Index) : List DataAccess :=
  match (siteAt i).scalar with
  | .LOAD (offset, reg, _, _, width) =>
    match (rX_bits reg).run s with
    | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, false⟩]
    | .error _ _ => []
  | .STORE (offset, _, reg, width) =>
    match (rX_bits reg).run s with
    | .ok base _ => [⟨base + sign_extend (m := 64) offset, width, true⟩]
    | .error _ _ => []
  | _ => []

def observation (base : Address) (i : Index) (s : Machine) : Event :=
  (sitePC base i, dataAt s i)

end Libp2p.PeerFind.RISCV64
