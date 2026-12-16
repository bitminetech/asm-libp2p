import Proofs.StreamQueueRISCV64Calls
noncomputable section
namespace Libp2p.StreamQueue.RISCV64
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

theorem allocEntry (e : Boundary c p s) (nz : c.q.count ≠ 0) (h : ToAlloc c p s t) :
    GSAlloc.RISCV64.Boundary c.alloc p t := by
  have d := e.alloc nz
  obtain ⟨st,pc,lr,sp,x,y,m⟩ := h
  have through := allocBridge st lr sp
  have f := (spillFrame e).change m
  exact ⟨pc,x,y,d.outputAligned,d.inputAligned,sp,lr,d.valid,d.textValid,d.stateSpan,d.inputSpan,d.outputSpan,
    fun j hj => (f.byteEq _ (e.allocCode j hj)).trans (d.image j hj),
    d.disjoint,d.even,d.returnEven,d.returnOutside,d.stateAligned,d.stackAligned,
    inputs d.valid d.fields (f.wordEq (by
      rintro j hj ⟨a,ha,eq⟩
      exact e.countApart j hj ⟨a,.inl ha,eq⟩))
      (fun i hi => f.wordEq (e.heapData i hi)),d.resumeExecutable,
    fun _ l => d.profile _ (through.trans l),
    fun _ l => d.fetch _ (through.trans l),fun _ l => d.read _ (through.trans l),
    fun _ l => d.readUnmasked _ (through.trans l),fun _ l => d.dataProfile _ (through.trans l),
    fun _ l => d.write _ (through.trans l),d.contiguous,d.ordinary,d.injective,d.apart⟩


end Libp2p.StreamQueue.RISCV64
