import Proofs.QuicStreamResetRISCV64Transfer
noncomputable section
namespace Libp2p.QuicStreamReset.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg28 put28 reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2100000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}

theorem spillChange (e : Boundary c p s) :
    Delta p c.localMem.Contains s (spills c p s) :=
  Delta.word e (Delta.refl _ _ _) (.inl rfl)
    (fun j hj => region_contains_offset _ e.frameValid _ (show j < 16 by omega)) _

theorem readField (e : Boundary c p s) {a : Address} (h : c.field a) :
    loadWord p (spills c p s) a = loadWord p s a := by
  apply mapped_equal
  intro i hi
  exact (spillChange e).view (e.fieldApart _ h i hi)


structure Miss (c : Call) (p : Mapping) (s t : Machine) : Prop where
  live : Live c p s t 30
  sp : t.regs.get? .x2 = some c.frame
  mem : t.mem = (spills c p s).mem

end Libp2p.QuicStreamReset.RISCV64
