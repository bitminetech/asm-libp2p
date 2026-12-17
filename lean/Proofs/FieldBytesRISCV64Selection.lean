import Proofs.ShellSizeRISCV64Steps
import Proofs.OnStreamCloseRISCV64Ops
import Proofs.KeepOutboundRISCV64BranchOps
import Proofs.FieldBytesRISCV64Invariant
import Proofs.ObservedRISCV64
import Proofs.ShellSizeRISCV64Steps

noncomputable section
namespace Libp2p.FieldBytes.RISCV64
open PbNext (Word word Byte source byteAt Fits Valid Stage Block Label Step Path Response empty invalid scalarResult addByte)
open PbNext (wideZero wideLow nextIndex nextShift nextByte)
open LeanRV64D hiding word
open LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30 reg31 put31)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

variable {i j : Fin 92}


structure EndReady (c : Call) (p : Mapping) (s t : Machine) (v : Slice) : Prop where
  live : Live c p s t 88
  mem : t.mem = s.mem
  src : t.regs.get? .x10 = some (source c.q c.request)
  io : t.regs.get? .x11 = some c.actions
  regs : t.regs.get? .x14 = some v.start ∧ t.regs.get? .x15 = some v.length

def After (c : Call) (p : Mapping) (s t : Machine) (o : Response) : Option Slice → Prop
  | none => Inv c p s t o.next.toNat (.scan 0 0 0)
  | some v => EndReady c p s t v

end Libp2p.FieldBytes.RISCV64
