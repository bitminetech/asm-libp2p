import Proofs.McPutRISCV64Reload
noncomputable section
namespace Libp2p.McPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


def first (c : Call) (p : Mapping) (s : Machine) :=
  (storeWord p (storeWord p (storeWord p (storeWord p (indexed c p s) (c.row) (word c.q.length)) (c.row+8) (c.q.id0)) (c.row+16) (c.q.id1)) (c.row+24) (c.q.id2))

def second (c : Call) (p : Mapping) (s : Machine) :=
  (storeWord p (storeWord p (storeWord p (storeWord p (first c p s) (c.row+32) (c.q.id3)) (c.row+40) (c.q.topic)) (c.row+48) (c.q.payload)) (c.row+56) (c.q.dataLength))


end Libp2p.McPut.RISCV64
