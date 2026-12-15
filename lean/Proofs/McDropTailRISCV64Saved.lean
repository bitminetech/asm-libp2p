import Proofs.McDropTailRISCV64Stack
noncomputable section
namespace Libp2p.McDropTail.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17 reg28 reg29 reg30 put28 put29 put30)
set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem readValues (e : Boundary c p s) (nz : c.q.used ≠ 0) (m : t.mem = (released c p s).mem) :
    loadWord p t c.frame = c.state ∧ loadWord p t (c.frame+8) = c.key ∧
    loadWord p t (c.key+32) = word (row c.q) := by
  have same : Frame p (fun _ => False) (released c p s) t := (Frame.refl _ _ _).change m
  have rd (a : Word) := same.wordEq (x:=a) (fun _ _ ⟨_,h,_⟩ => h)
  have clear := e.metadataClear _ ⟨rfl,.inr (.inr (.inl rfl))⟩ e.rowOutside
  exact ⟨(rd _).trans (spilled e).1,(rd _).trans (spilled e).2.1,
    (((releasedFrame e).change m).wordEq clear).trans (e.data.2 nz).1⟩


end Libp2p.McDropTail.RISCV64
