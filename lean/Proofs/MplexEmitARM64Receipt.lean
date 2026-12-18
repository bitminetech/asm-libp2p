import Proofs.MplexEmitReceipts
import Proofs.PeerEvictARM64Memory
import Models.MplexEmitARM64Loan
import Proofs.MplexEmitARM64Space
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem aside (a x : Word) (apart : Apart a x) (m : Memory) (v : Word) :
    Memory.read64 (Memory.write64 m x v) a = Memory.read64 m a := by
  have h : PeerEvict.ARM64.Stable (Contains x 8) m (m.write64 x v) :=
    (PeerEvict.ARM64.Stable.refl _ _).word (fun _ ha => ha)
  exact h.read64 (fun i hi ⟨j,eq⟩ => apart i hi j.val j.isLt eq)

private theorem receiptWord (m : Memory) (a v : Word)
    (head : ∀ j < 8, m.read8 (a + word j) = ((word (bytes v).length) >>> (8*j)).setWidth 8)
    (body : ∀ j < 16, m.read8 (a+8+word j) = ((bytes v)[j]?).getD 0) :
    RecordOK (Memory.read64 m) m.read8 a v := by
  have size : (bytes v).length ≤ 10 := by
    simpa [bytes] using VarintPut.reference_length_le (UInt64.ofBitVec v)
  constructor
  · simp only [Memory.read64,BitVec.add_zero]
    have byte0 : m.read8 (a) = ((word (bytes v).length) >>> (0 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 0 (by decide)
    have byte1 : m.read8 (a+1#64) = ((word (bytes v).length) >>> (8 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 1 (by decide)
    have byte2 : m.read8 (a+2#64) = ((word (bytes v).length) >>> (16 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 2 (by decide)
    have byte3 : m.read8 (a+3#64) = ((word (bytes v).length) >>> (24 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 3 (by decide)
    have byte4 : m.read8 (a+4#64) = ((word (bytes v).length) >>> (32 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 4 (by decide)
    have byte5 : m.read8 (a+5#64) = ((word (bytes v).length) >>> (40 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 5 (by decide)
    have byte6 : m.read8 (a+6#64) = ((word (bytes v).length) >>> (48 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 6 (by decide)
    have byte7 : m.read8 (a+7#64) = ((word (bytes v).length) >>> (56 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 7 (by decide)
    rw [byte0,byte1,byte2,byte3,byte4,byte5,byte6,byte7]
    generalize (bytes v).length = n at size ⊢
    have range : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro j hj
    rw [body j (by omega),List.getElem?_eq_getElem hj,getElem!_pos (bytes v) j hj]
    rfl

theorem received {s t : State} {P : Word → Prop} {v : Invocation}
    (child : Child v s t) (loan : Borrowed P v s)
    (input : packed v (Memory.read64 s.mem) v.buffers.args)
    (mem : ResultMemory v s t) :
    reply v (Memory.read64 t.mem) t.mem.read8 := by
  obtain ⟨args,_,entry,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨k,len⟩ := input
    obtain ⟨_,_,_,_,a0,a1,_⟩ := args
    have h := mem.first
    have t2 := mem.second
    simp only [Invocation.first,Invocation.second] at a0 a1
    dsimp only at k len
    rw [a0,a1,k] at h
    rw [a0,a1] at t2
    simp only [show (8#64 : Word) = 8 by rfl,len,show ∀ x : Word, x+16+24#64 = x+40 by intro x; rw [BitVec.add_assoc]; rfl] at t2
    exact ⟨receiptWord _ _ _ h.1 h.2,receiptWord _ _ _ t2.1 t2.2⟩
  | consume pos part =>
    change t.mem.read64 (a.args+8) = ChunkTake.count part
    rw [mem]
    unfold ChunkTake.ARM64.result ChunkTake.ARM64.ptr ChunkTake.ARM64.arg HeapFree.ARM64.ptr HeapFree.ARM64.arg
    have pa : s.readReg64 .x0 = a.state := args.2.2.2.2.1
    have pb : s.readReg64 .x1 = a.args := args.2.2.2.2.2.1
    rw [pa,pb]
    exact countSlot (fun n v => PeerEvict.ARM64.readWordWrite _ _ _)
      (fun x hx => aside _ _ (loan.1 x hx)) (fun _ => rfl)

end Libp2p.MplexEmit.ARM64
