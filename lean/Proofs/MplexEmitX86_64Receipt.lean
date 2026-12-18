import Proofs.MplexEmitReceipts
import Proofs.PeerEvictX86_64Memory
import Models.MplexEmitX86_64Loan
import Proofs.MplexEmitX86_64Space
namespace Libp2p.MplexEmit.X86_64
open X86 hiding Region
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem aside (a x : Word) (apart : Apart a x) (m : Mem) (v : Word) :
    read (write m x v) a = read m a := by
  have h : PeerEvict.X86_64.Stable (VarintPut.X86_64.Region x 8) m (write m x v) :=
    PeerEvict.X86_64.Stable.word (fun _ _ => rfl) (fun _ ha => ha)
  apply h.read
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  exact apart i hi j hj eq

private theorem receiptWord (m : Mem) (a v : Word)
    (head : ∀ j < 8, m.read (a + word j) = ((word (bytes v).length) >>> (8*j)).setWidth 8)
    (body : ∀ j < 16, m.read (a+8+word j) = ((bytes v)[j]?).getD 0) :
    RecordOK (read m) m.read a v := by
  have size : (bytes v).length ≤ 10 := by
    simpa [bytes] using VarintPut.reference_length_le (UInt64.ofBitVec v)
  constructor
  · simp only [read,Mem.readSize,Size.bytes,Mem.readN,BitVec.add_assoc,BitVec.reduceAdd]
    have byte0 : m.read (a) = ((word (bytes v).length) >>> (0 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 0 (by decide)
    have byte1 : m.read (a+1) = ((word (bytes v).length) >>> (8 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 1 (by decide)
    have byte2 : m.read (a+2#64) = ((word (bytes v).length) >>> (16 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 2 (by decide)
    have byte3 : m.read (a+3#64) = ((word (bytes v).length) >>> (24 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 3 (by decide)
    have byte4 : m.read (a+4#64) = ((word (bytes v).length) >>> (32 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 4 (by decide)
    have byte5 : m.read (a+5#64) = ((word (bytes v).length) >>> (40 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 5 (by decide)
    have byte6 : m.read (a+6#64) = ((word (bytes v).length) >>> (48 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 6 (by decide)
    have byte7 : m.read (a+7#64) = ((word (bytes v).length) >>> (56 : Nat)).setWidth 8 := by
      simpa only [word,BitVec.add_zero,BitVec.reduceOfNat] using head 7 (by decide)
    rw [byte0,byte1,byte2,byte3,byte4,byte5,byte6,byte7]
    generalize (bytes v).length = n at size ⊢
    have range : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
    rcases range with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · intro j hj
    rw [body j (by omega),List.getElem?_eq_getElem hj,getElem!_pos (bytes v) j hj]
    rfl

theorem received {r : Rights} {s t : Cpu} {P : Word → Prop} {v : Invocation}
    (child : Child r v s t) (loan : Borrowed P v s)
    (input : packed v (read s.mem) v.buffers.args)
    (mem : ResultMemory v s t) :
    reply v (read t.mem) t.mem.read := by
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
    unfold read at k len
    rw [a0,a1,k] at h
    rw [a0,a1] at t2
    simp only [show (8#64 : Word) = 8 by rfl,len,show ∀ x : Word, x+16+24#64 = x+40 by intro x; rw [BitVec.add_assoc]; rfl] at t2
    exact ⟨receiptWord _ _ _ h.1 h.2,receiptWord _ _ _ t2.1 t2.2⟩
  | consume pos part =>
    change read t.mem (a.args+8) = ChunkTake.count part
    rw [mem]
    unfold ChunkTake.X86_64.result
    have pa : s.regs.rdi = a.state := args.2.2.2.2.1
    have pb : s.regs.rsi = a.args := args.2.2.2.2.2.1
    rw [pa,pb]
    exact countSlot (fun n v => PeerEvict.X86_64.readStored _ _ _)
      (fun x hx => aside _ _ (loan.2.1 x hx)) (fun n => aside _ _ loan.1 n _)

end Libp2p.MplexEmit.X86_64
