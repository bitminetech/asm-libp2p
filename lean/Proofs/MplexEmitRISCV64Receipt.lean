import Proofs.MplexEmitReceipts
import Models.MplexEmitRISCV64Loan
import Proofs.MplexEmitRISCV64Space
noncomputable section
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem sameLoad {p : Mapping} {s t : Machine} (h : t.mem = s.mem) (x : Word) :
    ChunkTake.RISCV64.loadWord p t x = ChunkTake.RISCV64.loadWord p s x :=
  congrFun (ChunkTake.RISCV64.sameRead p h) x

private theorem receiptWord (p : Mapping) (m : Machine) (a v : Word)
    (head : ∀ j < 8, (p.view m).byteAt (a + word j) = ((word (bytes v).length) >>> (8*j)).setWidth 8)
    (body : ∀ j < 16, (p.view m).byteAt (a+8+word j) = ((bytes v)[j]?).getD 0) :
    RecordOK (ChunkTake.RISCV64.loadWord p m) (p.view m).byteAt a v := by
  have size : (bytes v).length ≤ 10 := by
    simpa [bytes] using VarintPut.reference_length_le (UInt64.ofBitVec v)
  constructor
  · simp only [ChunkTake.RISCV64.loadWord,mappedBytes,BitVec.add_assoc,BitVec.reduceAdd]
    have byte0 : (p.view m).byteAt (a) = ((word (bytes v).length) >>> (0 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 0 (by decide)
    have byte1 : (p.view m).byteAt (a+1#64) = ((word (bytes v).length) >>> (8 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 1 (by decide)
    have byte2 : (p.view m).byteAt (a+2#64) = ((word (bytes v).length) >>> (16 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 2 (by decide)
    have byte3 : (p.view m).byteAt (a+3#64) = ((word (bytes v).length) >>> (24 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 3 (by decide)
    have byte4 : (p.view m).byteAt (a+4#64) = ((word (bytes v).length) >>> (32 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 4 (by decide)
    have byte5 : (p.view m).byteAt (a+5#64) = ((word (bytes v).length) >>> (40 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 5 (by decide)
    have byte6 : (p.view m).byteAt (a+6#64) = ((word (bytes v).length) >>> (48 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 6 (by decide)
    have byte7 : (p.view m).byteAt (a+7#64) = ((word (bytes v).length) >>> (56 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 7 (by decide)
    rw [byte0,byte1,byte2,byte3,byte4,byte5,byte6,byte7]
    generalize (bytes v).length = n at size ⊢
    have range : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro j hj
    rw [body j (by omega),List.getElem?_eq_getElem hj,getElem!_pos (bytes v) j hj]
    rfl

theorem received {p : Mapping} {s t : Machine} {P : Word → Prop} {v : Invocation}
    (child : Child p v s t) (loan : Borrowed p P v s)
    (input : packed v (ChunkTake.RISCV64.loadWord p s) v.buffers.args)
    (mem : ResultMemory p v s t) :
    reply v ((ChunkTake.RISCV64.loadWord p) t) (p.view t).byteAt := by
  obtain ⟨args,_,entry,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨k,len⟩ := input
    obtain ⟨h,t2,_⟩ := mem
    unfold ChunkTake.RISCV64.loadWord at k len
    simp only [VarintPut.RISCV64.outputBytes,VarintPut.RISCV64.bytes,Invocation.first,Invocation.second,
      k,len,show ∀ x : Word, x+16+24 = x+40 by intro x; rw [BitVec.add_assoc]; rfl] at h t2
    exact ⟨receiptWord _ _ _ _ h.1 h.2,receiptWord _ _ _ _ t2.1 t2.2⟩
  | consume pos part =>
    change ChunkTake.RISCV64.loadWord p t (a.args+8) = ChunkTake.count part
    let c := chunk_takeCall ⟨base,back,stack,a,q,.consume pos part⟩ pos part
    have m : t.mem = (ChunkTake.RISCV64.result c p s).mem := mem
    rw [sameLoad m]
    unfold ChunkTake.RISCV64.result
    refine countSlot (arg:=c.input) (fun n v => MplexHeader.RISCV64.mapped_saved_word _ _ _ _ loan.1)
      (fun x hx n v => MplexHeader.RISCV64.mapped_outside_word _ _ _ _ _ ?_) (fun _ => rfl)
    intro i hi j hj
    have cont : p.physical (c.input+8+BitVec.ofNat 64 i) = p.physical (c.input+8)+word i := loan.1 i hi
    rw [cont]
    exact loan.2.1 x hx i hi j hj

end Libp2p.MplexEmit.RISCV64
