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
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Mapping} {s t u : Machine}



theorem emitEq (p : Mapping) (a : Word) (xs : List Byte) (eq : s.mem = t.mem) :
    (GSRpc.emit (MsPut.RISCV64.writeByte p) a s xs).mem =
      (GSRpc.emit (MsPut.RISCV64.writeByte p) a t xs).mem := by
  induction xs generalizing s t a with
  | nil => exact eq
  | cons x xs ih =>
    rw [GSRpc.emit,GSRpc.emit]
    exact ih _ (MsPut.RISCV64.byte_congr eq)

section
open GSRpc.RISCV64

theorem rpcEq (p : Mapping) (d : GSRpc.RISCV64.Call) (eq : s.mem = t.mem) :
    (GSRpc.RISCV64.result d p s).mem = (GSRpc.RISCV64.result d p t).mem := by
  have spill : (GSRpc.RISCV64.spills d p s).mem = (GSRpc.RISCV64.spills d p t).mem :=
    storeEq (storeEq (storeEq eq d.frame d.caller p) (d.frame+8) d.state p) (d.frame+16) d.input p
  have startEq : (GSRpc.RISCV64.saved d p s).mem = (GSRpc.RISCV64.saved d p t).mem :=
    by
      unfold GSRpc.RISCV64.saved GSRpc.prepare
      apply GSRpc.RISCV64.storeEq
      exact GSRpc.RISCV64.storeEq spill _ _ _
  have alloc : (GSRpc.RISCV64.allocated d p s).mem = (GSRpc.RISCV64.allocated d p t).mem :=
    by
      unfold GSRpc.RISCV64.allocated GSAlloc.expected
      exact GSAlloc.RISCV64.sameWrites p d.state d.input startEq (GSAlloc.reference d.q.heap)
  have enc : (GSRpc.RISCV64.encoded d p s).mem = (GSRpc.RISCV64.encoded d p t).mem := by
    unfold GSRpc.RISCV64.encoded GSRpc.encode
    split
    · exact alloc
    exact emitEq p _ _ alloc
  rw [GSRpc.RISCV64.resultEq,GSRpc.RISCV64.resultEq]
  exact GSRpc.RISCV64.storeEq enc (d.input+8) (GSRpc.place d.q) p
end

theorem pushEq (p : Mapping) (d : GSPush.RISCV64.Call) (eq : s.mem = t.mem) :
    (GSPush.RISCV64.result d p s).mem = (GSPush.RISCV64.result d p t).mem := by
  have spill : (GSPush.RISCV64.spills d p s).mem = (GSPush.RISCV64.spills d p t).mem :=
    storeEq eq d.frame d.caller p
  unfold GSPush.RISCV64.result GSPush.reference
  split
  · unfold GSPush.enqueue
    exact storeEq (storeEq (storeEq (storeEq spill (GSPush.link d.state d.q) d.q.heap.offset p)
      (GSPush.stream d.state d.q+96) d.q.heap.offset p)
      (GSPush.stream d.state d.q+104) (d.q.queued+d.q.length) p) (d.input+8) 1 p
  · have same := HeapFree.RISCV64.sameWrites p d.state (storeEq spill (d.input+8) 0 p)
      (HeapFree.reference d.q.heap)
    dsimp only [HeapFree.expected,id]
    exact same

end Libp2p.GSSendPartial.RISCV64
