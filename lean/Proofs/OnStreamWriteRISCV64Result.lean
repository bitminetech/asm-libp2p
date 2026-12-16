import Proofs.StreamQueueRISCV64Equal
import Proofs.StreamAbortRISCV64Equal
import Proofs.OnStreamWriteRISCV64Lookup
noncomputable section
namespace Libp2p.OnStreamWrite.RISCV64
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


attribute [local instance] AppStream.RISCV64.fixedPlacement AppStream.RISCV64.fixedStream

theorem queueEq (k : StreamQueue.RISCV64.Call) (p : Mapping) (h : t.mem = u.mem) :
    (StreamQueue.RISCV64.result k p t).mem = (StreamQueue.RISCV64.result k p u).mem := by
  unfold StreamQueue.RISCV64.result
  have d : (StreamQueue.RISCV64.saved k p t).mem = (StreamQueue.RISCV64.saved k p u).mem :=
    StreamQueue.RISCV64.storeEq h
  split
  · exact d
  next nz =>
    unfold StreamQueue.reference
    rw [if_neg nz,if_neg nz]
    have g : (StreamQueue.RISCV64.spill k p (StreamQueue.RISCV64.saved k p t)).mem =
        (StreamQueue.RISCV64.spill k p (StreamQueue.RISCV64.saved k p u)).mem :=
      StreamQueue.RISCV64.storeEq (StreamQueue.RISCV64.storeEq (StreamQueue.RISCV64.storeEq d))
    have f := StreamQueue.RISCV64.heapEq p k.state k.key k.q.heap g
    dsimp only
    split
    · exact f
    · apply StreamQueue.RISCV64.emitEq
      exact StreamQueue.RISCV64.storeEq (StreamQueue.RISCV64.storeEq (StreamQueue.RISCV64.storeEq f))

theorem abortEq (k : StreamAbort.RISCV64.Call) (p : Mapping) (h : t.mem = u.mem) :
    (StreamAbort.RISCV64.result k p t).mem = (StreamAbort.RISCV64.result k p u).mem := by
  apply StreamAbort.RISCV64.resetMemory
  have g : (StreamAbort.RISCV64.spills k p t).mem = (StreamAbort.RISCV64.spills k p u).mem :=
    StreamQueue.RISCV64.storeEq h
  unfold StreamAbort.RISCV64.pending StreamAbort.emit
  cases StreamAbort.delivery k.q
  · exact g
  · exact storeEq (storeEq (storeEq (storeEq g _ _ p) _ _ p) _ _ p) _ _ p
  · exact storeEq (storeEq (storeEq (storeEq (storeEq g _ _ p) _ _ p) _ _ p) _ _ p) _ _ p

theorem putTail (e : Boundary c p s) (d : Delta p c.rest (spills c p s) t)
    (i : Nat) (lo : 40 ≤ i) (hi : i+8 ≤ 80) (ok : c.writable (c.frame+word i)) (v : Word) :
    Delta p c.rest (spills c p s) (storeWord p t (c.frame+word i) v) :=
  Delta.set e d ok (fun _ h => .inl (tailPart lo hi h)) v

end Libp2p.OnStreamWrite.RISCV64
