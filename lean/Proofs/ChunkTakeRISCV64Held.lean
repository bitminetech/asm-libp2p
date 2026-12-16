import Proofs.ChunkTakeRISCV64Control
import Proofs.ChunkTakeRISCV64Byte
noncomputable section
namespace Libp2p.ChunkTake.RISCV64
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


structure Probe (c : Call) (p : Mapping) (s t : Machine) (i : Fin 42) : Prop where
  live : Live c p s t i
  st : t.regs.get? .x10 = some (c.state)
  arg : t.regs.get? .x11 = some (c.input)
  sp : t.regs.get? .x2 = some (c.frame)
  ch : t.regs.get? .x14 = some (chunk c.state c.q)
  len : t.regs.get? .x15 = some (c.q.length)
  sent : t.regs.get? .x16 = some (c.q.sent)
  out : t.regs.get? .x12 = some (c.output)
  left : t.regs.get? .x17 = some (remaining c.q)
  lim : t.regs.get? .x5 = some (c.q.limit)
  mem : t.mem = (spills c p s).mem

structure Ready (c : Call) (p : Mapping) (s t : Machine)  : Prop where
  live : Live c p s t 10
  st : t.regs.get? .x10 = some (c.state)
  arg : t.regs.get? .x11 = some (c.input)
  sp : t.regs.get? .x2 = some (c.frame)
  ch : t.regs.get? .x14 = some (chunk c.state c.q)
  len : t.regs.get? .x15 = some (c.q.length)
  sent : t.regs.get? .x16 = some (c.q.sent)
  out : t.regs.get? .x12 = some (c.output)
  amount : t.regs.get? .x17 = some (count c.q)
  mem : t.mem = (spills c p s).mem

structure Held (c : Call) (p : Mapping) (s t : Machine) (src dst : Word) (n : Nat) (m : Machine) : Prop where
  live : Live c p s t 15
  st : t.regs.get? .x10 = some (c.state)
  arg : t.regs.get? .x11 = some (c.input)
  sp : t.regs.get? .x2 = some (c.frame)
  ch : t.regs.get? .x14 = some (chunk c.state c.q)
  len : t.regs.get? .x15 = some (c.q.length)
  sent : t.regs.get? .x16 = some (c.q.sent)
  total : t.regs.get? .x17 = some (count c.q)
  srcReg : t.regs.get? .x13 = some (src)
  dstReg : t.regs.get? .x12 = some (dst)
  num : t.regs.get? .x5 = some (word n)
  mem : t.mem = (m).mem

structure DoneCopy (c : Call) (p : Mapping) (s t : Machine)  : Prop where
  live : Live c p s t 22
  st : t.regs.get? .x10 = some (c.state)
  arg : t.regs.get? .x11 = some (c.input)
  sp : t.regs.get? .x2 = some (c.frame)
  ch : t.regs.get? .x14 = some (chunk c.state c.q)
  len : t.regs.get? .x15 = some (c.q.length)
  sent : t.regs.get? .x16 = some (c.q.sent)
  total : t.regs.get? .x17 = some (count c.q)
  mem : t.mem = (copied c p s).mem

structure Booked (c : Call) (p : Mapping) (s t : Machine) (i : Fin 42) : Prop where
  live : Live c p s t i
  st : t.regs.get? .x10 = some (c.state)
  arg : t.regs.get? .x11 = some (c.input)
  sp : t.regs.get? .x2 = some (c.frame)
  ch : t.regs.get? .x14 = some (chunk c.state c.q)
  len : t.regs.get? .x15 = some (c.q.length)
  sent : t.regs.get? .x16 = some (c.q.sent+count c.q)
  streamReg : t.regs.get? .x12 = some (stream c.state c.q)
  mem : t.mem = (updated c p s).mem


end Libp2p.ChunkTake.RISCV64
