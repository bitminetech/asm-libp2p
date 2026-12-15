import Proofs.ConnOutRISCV64Writes
import Proofs.ConnOutRISCV64Branch

noncomputable section
namespace Libp2p.ConnOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchWord region_contains_offset address_offset)
open MplexHeader.RISCV64 (execute_stack_adjust execute_call execute_saved_return mapped_equal
  mapped_saved_word mapped_outside_word)
open ConnHandle.RISCV64 (read_x1 read_x2 write_x1)
open IdxFind.RISCV64 (reg5 reg6 reg7 reg10 reg11 reg12 reg13 reg14 reg15 reg16 reg17 put5 put6 put7 put10 put11 put12 put13 put14 put15 put16 put17)
set_option maxRecDepth 100000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}


theorem noiseResult (e : Boundary c p s) (h : NoiseArgs c p s t) :
    (NoiseOut.RISCV64.resultState c.noise p t).mem = (booked c p s).mem := by
  unfold NoiseOut.RISCV64.resultState booked book reservation
  rw [lengths e.valid,mode e,request e.valid,(size e.valid).1]
  cases NoiseOut.reserve c.q.lengths c.q.transport c.q.message.total with
  | full => exact h.mem
  | reserved off next =>
    dsimp only
    apply VarintLength.RISCV64.patchWord_mem_congr
    split
    · exact VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h.mem
    · apply VarintLength.RISCV64.patchWord_mem_congr
      exact VarintLength.RISCV64.patchWord_mem_congr _ _ _ _ h.mem

theorem noiseStatus (v : Valid c.q) : NoiseOut.RISCV64.statusWord c.noise = status c.q := by
  have hu : c.noise.used.toNat = c.q.used := congrArg NoiseOut.Lengths.used (lengths v)
  unfold NoiseOut.RISCV64.statusWord
  rw [request v,hu]
  by_cases f : c.q.message.total ≤ NoiseOut.capacity - c.q.used
  · rw [if_pos f,success v f]
  rw [if_neg f,full v f]

theorem returnedPC {base stop : Address} {trace : List NoiseOut.RISCV64.Observation}
    (run : NoiseOut.RISCV64.FirstReturn base stop t trace u) : u.regs.get? .PC = some stop := by
  induction run with
  | done _ returned => exact returned
  | next _ _ _ _ _ _ _ _ ih => exact ih

structure Resume (c : Call) (p : Mapping) (s t : Machine) (i : Fin 28) : Prop where
  live : Live c p s t i
  mem : t.mem = (booked c p s).mem
  sp : t.regs.get? .x2 = some c.frameBase
  code : t.regs.get? .x10 = some (status c.q)

theorem invokeNoise (e : Boundary c p s) (h : NoiseArgs c p s t) :
    ∃ u, NoiseOut.RISCV64.Run c.noise t u ∧ Resume c p s u 10 := by
  have cb := noiseBoundary e h
  obtain ⟨u,run,st,code,mem⟩ := NoiseOut.RISCV64.closed_refinement cb.boundary cb.loaded
  have same := mem.trans (noiseResult e h)
  exact ⟨u,run.serial,⟨stableNoise h.stable st,keepImage e (allEdits e ((altered e).same same))
    (owned e),returnedPC run.serial⟩,same,(st.1.registers .x2 rfl).trans h.sp,
    code.trans (congrArg some (noiseStatus e.valid))⟩

end Libp2p.ConnOut.RISCV64
