import Proofs.StreamOpenRISCV64Ranges
noncomputable section
namespace Libp2p.StreamOpen.RISCV64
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



open SeenFind (AtByte)


theorem initLocal (e : Boundary c p s) : Delta p c.localMem.Contains s (initial c p s) :=
  Delta.set e (spillChange e) (stackWrite 48 (by decide) (by decide))
    (fun _ h => framePart e (i:=48) (by decide) h) (conn c.q)

theorem initRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (initial c p s) :=
  packet e (Delta.refl p c.rest (spills c p s)) 48 (by decide) (by decide) (by decide) (conn c.q)

def reserved (c : Call) (p : Mapping) (s : Machine) :=
  reserve (storeWord p) c.state c.q (initial c p s)

theorem reserveRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (reserved c p s) := by
  unfold reserved reserve
  split
  · exact initRest e
  · exact Delta.set e (initRest e) (connWrite e 1488 (by decide) (by decide))
      (fun _ h => .inr (.inl (connPart e 1488 (by decide) h))) (following c.q)

theorem allocRest (e : Boundary c p s) : Delta p c.rest (spills c p s) (allocMem c p s) :=
  packet e (packet e (reserveRest e) 56 (by decide) (by decide) (by decide) (wire c.q))
    64 (by decide) (by decide) (by decide) 1

end Libp2p.StreamOpen.RISCV64
