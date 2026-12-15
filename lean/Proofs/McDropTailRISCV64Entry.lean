import Proofs.McDropTailRISCV64Calls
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

theorem freeEntry (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : ToFree c p s t) :
    HeapFree.RISCV64.Boundary c.free p t := by
  have d := e.free nz
  obtain ⟨st,pc,lr,sp,x,y,m⟩ := h
  have through := freeBridge st lr sp
  have f := (spillFrame e).change m
  exact ⟨pc,x,y,sp,lr,d.valid,d.textValid,d.heapValid,d.argValid,
    fun j hj => (f.byteEq _ (e.freeCode j hj)).trans (d.image j hj),
    d.even,d.returnEven,d.returnOutside,d.stateAligned,d.inputAligned,d.stackAligned,
    inputs d.inputs (f.wordEq e.argument) (fun z hz => f.wordEq (e.heapData z hz)),d.resumeExecutable,
    fun _ l => d.profile _ (through.trans l),
    fun _ l => d.fetch _ (through.trans l),fun _ l => d.read _ (through.trans l),
    fun _ l => d.readUnmasked _ (through.trans l),fun _ l => d.dataProfile _ (through.trans l),
    fun _ l => d.write _ (through.trans l),d.contiguous,d.ordinary,d.injective,d.apart⟩

theorem delEntry (e : Boundary c p s) (nz : c.q.used ≠ 0) (h : ToDel c p s t) :
    IdxDel.RISCV64.Boundary c.del p t := by
  have d := e.del nz
  obtain ⟨st,pc,lr,sp,x,y,z,m⟩ := h
  have through := delBridge st lr sp
  have f := (countFrame e).change m
  refine ⟨d.valid,d.layout,x,y,z,lr,pc,⟨_,sp,(e.free nz).stackAligned⟩,d.textValid,
    fun j hj => (f.byteEq _ (e.delCode j hj)).trans (d.image j hj),?_,
    d.even,d.returnEven,d.returnOutside,d.resumeExecutable,
    fun _ l => d.multiplyProfile _ (through.trans l),fun _ l => d.profile _ (through.trans l),
    fun _ l => d.fetch _ (through.trans l),fun _ l => d.read _ (through.trans l),
    fun _ l => d.readUnmasked _ (through.trans l),fun _ l => d.dataProfile _ (through.trans l),
    fun _ l => d.write _ (through.trans l),d.contiguous,d.ordinary,d.injective,d.apart⟩
  refine transferred d.valid e.delData d.data (fun _ hx => f.wordEq hx) ?_ (fun _ hx => f.byteEq _ hx)
  intro a ha
  exact congrArg (fun v : BitVec 32 => v.setWidth 32)
    (mapped_equal (v:=p.view t) (w:=p.view s) (a:=a) 4 (fun j hj => f.byteEq _ (ha j hj)))

end Libp2p.McDropTail.RISCV64
