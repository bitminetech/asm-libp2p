import Proofs.StreamOpenRISCV64Bound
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




theorem putEq {a v : Word} (h : s.mem = t.mem) :
    (storeWord p s a v).mem = (storeWord p t a v).mem := storeEq h _ _ p

theorem allocEq (d : StreamNew.RISCV64.Call) (p : Mapping) (h : s.mem = t.mem) :
    (StreamNew.RISCV64.result d p s).mem = (StreamNew.RISCV64.result d p t).mem := by
  have m : (StreamNew.RISCV64.setupMem d p s).mem = (StreamNew.RISCV64.setupMem d p t).mem :=
    putEq (putEq (putEq (putEq (putEq (putEq (putEq h))))))
  have a := StreamNew.RISCV64.sameReserve d p m
  unfold StreamNew.RISCV64.result StreamNew.reference
  split
  · exact a
  · unfold StreamNew.link StreamNew.populate
    split
    · exact putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (a))))))))))))
    · exact putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (putEq (a)))))))))))))

theorem offerEq (d : StreamPropose.RISCV64.Call) (p : Mapping)
    (v : StreamPropose.Valid d.q) (h : s.mem = t.mem) :
    (StreamPropose.RISCV64.result d p s).mem = (StreamPropose.RISCV64.result d p t).mem := by
  unfold StreamPropose.RISCV64.result
  split
  · exact StreamPropose.RISCV64.gossipResult d.gossip p (v.gossip ‹_›).2
      (show (StreamPropose.RISCV64.packed d p s).mem = (StreamPropose.RISCV64.packed d p t).mem from
        putEq (putEq (putEq (putEq (putEq (putEq h))))))
  · exact StreamPropose.RISCV64.appResult d.app p (v.app ‹_›).1
      (show (StreamPropose.RISCV64.application d p s).mem = (StreamPropose.RISCV64.application d p t).mem from
        putEq (putEq (putEq (putEq h))))

theorem disposeEq (d : StreamFree.RISCV64.Call) (p : Mapping) (h : s.mem = t.mem) :
    (StreamFree.RISCV64.result d p s).mem = (StreamFree.RISCV64.result d p t).mem := by
  have initial : (StreamFree.RISCV64.spills d p s).mem =
      (StreamFree.RISCV64.spills d p t).mem :=
    putEq (putEq (putEq h))
  have a : (StreamFree.RISCV64.queued d p s).mem = (StreamFree.RISCV64.queued d p t).mem :=
    StreamFree.RISCV64.sameReset d p initial
  have r : (StreamFree.RISCV64.freed d p s).mem = (StreamFree.RISCV64.freed d p t).mem :=
    HeapFree.RISCV64.sameWrites p d.state a (HeapFree.reference d.q.rpc)
  have b : (StreamFree.RISCV64.released d p s).mem = (StreamFree.RISCV64.released d p t).mem :=
    HeapFree.RISCV64.sameWrites p d.state r (HeapFree.reference d.q.proposals)
  have r0 : (StreamFree.RISCV64.retired d p s).mem = (StreamFree.RISCV64.retired d p t).mem :=
    by
      unfold StreamFree.RISCV64.retired StreamFree.retire
      apply storeEq
      apply storeEq
      apply storeEq
      apply storeEq
      apply storeEq
      exact b
  have u0 : (StreamFree.RISCV64.unlinked d p s).mem = (StreamFree.RISCV64.unlinked d p t).mem := by
    unfold StreamFree.RISCV64.unlinked StreamFree.unlink
    split
    · exact r0
    · exact putEq r0
  have d0 : (StreamFree.RISCV64.detached d p s).mem = (StreamFree.RISCV64.detached d p t).mem :=
    by
      unfold StreamFree.RISCV64.detached StreamFree.detach
      apply storeEq
      apply storeEq
      apply storeEq
      exact u0
  unfold StreamFree.RISCV64.result StreamFree.reference
  split
  · exact d0
  · unfold StreamFree.leave
    apply storeEq
    apply storeEq
    apply storeEq
    exact d0

end Libp2p.StreamOpen.RISCV64
