import Models.ShellClockRISCV64Schedule
import Proofs.Baseline
namespace Libp2p.ShellClock.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

open Libp2p.VarintLength.RISCV64 (patchWord)

def store (p : Placement) (s : Machine) (address value : Address) :=
  patchWord s (p.physical address) value

def Affects (p : Placement) (state : Address) (offset size : Nat) (x : Nat) :=
  ∃ j < size, (p.physical (state+word (offset+j))).toNat = x

def Frame (p : Placement) (state : Address) (s t : Machine) :=
  ∀ a : Nat, ¬ Affects p state 0 56 a → t.mem[a]? = s.mem[a]?

def Written (p : Placement) (t : Machine) (address value : Address) :=
  ∀ j < 8, (p.view t).byteAt (address + word j) = (value >>> (8*j)).setWidth 8

def resultAt (p : Placement) (state : Address) (x : Tick) (t : Machine) :=
  Written p t (state+40) x.micros ∧ Written p t state x.now ∧ Written p t (state+48) x.epoch ∧
  ∀ j : Fin 32, (p.view t).byteAt (state+8+word j.val) = x.random j

def arguments (state : Address) (u : Machine) (i : Fin 34) : Prop :=
  if i.val = 27 then
    u.regs.get? .x10 = some (state+8) ∧ u.regs.get? .x11 = some 32 ∧
    u.regs.get? .x12 = some 0 ∧ u.regs.get? .x17 = some 278
  else
    u.regs.get? .x10 = some (if i.val = 4 then 1 else 0) ∧
    u.regs.get? .x11 = some (state+8) ∧ u.regs.get? .x17 = some 113

structure Ready (base state : Address) (u : Machine) (i : Fin 34) : Prop where
  pc : u.regs.get? .PC = some (sitePC base i)
  inputs : arguments state u i
  stack : ∃ sp : Address, u.regs.get? .x2 = some sp ∧ sp.toNat % 16 = 0
  fetched : (fetch ()).run u = .ok (.F_Base 0x00000073) u
  decoded : (siteAt i).encoding.decode.run u = .ok (.ECALL ()) u

def answer (p : Placement) (state : Address) (v : Machine) (q : Samples) (i : Fin 34) : Prop :=
  match i.val with
  | 4 => v.regs.get? .x10 = some q.first ∧ (q.first = 0 →
      mappedBytes (p.view v) (state+8) 8 = q.sec ∧ mappedBytes (p.view v) (state+16) 8 = q.nano)
  | 19 => v.regs.get? .x10 = some q.second ∧ (q.second = 0 →
      mappedBytes (p.view v) (state+8) 8 = q.realtime)
  | 27 => v.regs.get? .x10 = some q.entropy ∧ (q.entropy = 32 →
      ∀ j : Fin 32, (p.view v).byteAt (state+8+word j.val) = q.bytes j)
  | _ => False

/-- Linux has completed the synchronous write and retains no access to the buffer. -/
structure Reply (p : Placement) (base state : Address) (u v : Machine) (q : Samples)
    (i : Fin 34) : Prop where
  stable : Stable p u v
  pc : v.regs.get? .PC = some (sequentialTarget base i)
  pointer : v.regs.get? .x16 = u.regs.get? .x16
  result : answer p state v q i
  outside : ∀ a : Nat, ¬Affects p state 8 (if i.val = 27 then 32 else 16) a →
    v.mem[a]? = u.mem[a]?

end Libp2p.ShellClock.RISCV64
