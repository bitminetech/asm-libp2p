import Proofs.GSSendPartialRISCV64Congruence
import Proofs.GSSendPartialRISCV64Shifts
import Proofs.GSSendPartialRISCV64Nested
noncomputable section
namespace Libp2p.GSSendPartial.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


structure Counting (d : Word) (c : Call) (p : Mapping) (s t : Machine) (i : Fin 62) (x acc : Word) (m : Machine) : Prop where
  live : Live c p s t i
  state : t.regs.get? .x10 = some (c.state)
  arg : t.regs.get? .x11 = some d
  sp : t.regs.get? .x2 = some (c.frame)
  xreg : t.regs.get? .x12 = some (x)
  areg : t.regs.get? .x13 = some (acc)
  mem : t.mem = (m).mem

structure Cursor (d : Word) (c : Call) (p : Mapping) (s t : Machine) (i : Fin 62) (x : Word) (m : Machine) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some d
  xreg : t.regs.get? .x12 = some (x)
  mem : t.mem = (m).mem

structure Writing (d : Word) (c : Call) (p : Mapping) (s t : Machine) (i : Fin 62) (x v : Word) (m : Machine) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some (c.frame)
  arg : t.regs.get? .x11 = some d
  xreg : t.regs.get? .x12 = some (x)
  state : t.regs.get? .x13 = some c.eventPtr
  value : t.regs.get? .x14 = some (v)
  limit : t.regs.get? .x16 = some (128)
  mem : t.mem = (m).mem


structure Ready (c : Call) (p : Mapping) (s t : Machine) (i : Fin 62) (m : Machine) : Prop where
  live : Live c p s t i
  sp : t.regs.get? .x2 = some c.frame
  mem : t.mem = m.mem


end Libp2p.GSSendPartial.RISCV64
