import Proofs.YamuxEmitReceipts
import Proofs.PeerEvictX86_64Memory
import Models.YamuxEmitX86_64Loan
import Proofs.YamuxEmitX86_64Space
namespace Libp2p.YamuxEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem readBack (m : Mem) (p : Word) (bytes : List (BitVec 8)) (i : Nat)
    (bound : bytes.length ≤ 12) (hi : i < bytes.length) :
    Mem.read (YamuxHeader.X86_64.writeBytes m p bytes) (p+word i) = bytes[i]! := by
  induction bytes generalizing m p i with
  | nil => simp at hi
  | cons b rest ih =>
    simp only [List.length_cons] at hi bound
    rw [YamuxHeader.X86_64.writeBytes]
    cases i with
    | zero =>
      have outside : ∀ j < rest.length, p ≠ p+1+word j := by
        intro j hj
        rw [BitVec.add_assoc,show (1 : Word) = word 1 from rfl,word,← BitVec.ofNat_add]
        intro eq
        have h : BitVec.ofNat 64 (1+j) = 0#64 := by
          calc
            _ = p + BitVec.ofNat 64 (1+j) - p := by bv_omega
            _ = 0#64 := by rw [← eq,BitVec.sub_self]
        have v := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt
          (show 1+j < 2^64 by omega)] at v
        omega
      rw [show p+word 0 = p from BitVec.add_zero _]
      rw [YamuxHeader.X86_64.writeBytes_outside _ _ _ _ outside]
      change (m.write p b).read p = b
      simp [Mem.read,Mem.write]
    | succ i =>
      have step : p+word (i+1) = p+1+word i := by
        rw [Nat.add_comm,word,BitVec.ofNat_add,← BitVec.add_assoc]
        rfl
      rw [step,ih (Mem.write m p b) (p+1) i (by omega) (by omega)]
      rfl

theorem aside (a x : Word) (apart : Apart a x) (m : Mem) (v : Word) :
    read (write m x v) a = read m a := by
  have h : PeerEvict.X86_64.Stable (VarintPut.X86_64.Region x 8) m (write m x v) :=
    PeerEvict.X86_64.Stable.word (fun _ _ => rfl) (fun _ ha => ha)
  apply h.read
  rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
  exact apart i hi j hj eq

theorem received {r : Rights} {s t : Cpu} {P : Word → Prop} {v : Invocation}
    (child : Child r v s t) (loan : Borrowed P v s)
    (input : packed v (read s.mem) v.buffers.args)
    (mem : ResultMemory v s t) :
    reply v (read t.mem) t.mem.read := by
  obtain ⟨args,entry,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨kind,flags,id,len⟩ := input
    intro j hj
    obtain ⟨_,_,_,_,a0,a1,a2,extra⟩ := args
    obtain ⟨a3,a4⟩ := extra val rfl
    change s.regs.rdi = a.args at a0
    change s.regs.rsi = a.args+8 at a1
    change s.regs.rdx = a.args+16 at a2
    change t.mem.read (a.args+32+word j) = (Header.bytes q val.header)[j]!
    rw [mem]
    unfold YamuxHeader.X86_64.referenceMemory
    unfold read at kind flags id len
    simp only [a0,a1,a2,a3,a4,kind,flags,id,len]
    exact readBack _ _ _ _ (by exact Nat.le_refl 12) hj
  | consume pos part =>
    change read t.mem (a.args+8) = ChunkTake.count part
    rw [mem]
    unfold ChunkTake.X86_64.result
    have pa : s.regs.rdi = a.state := args.2.2.2.2.1
    have pb : s.regs.rsi = a.args := args.2.2.2.2.2.1
    rw [pa,pb]
    exact countSlot (fun n v => PeerEvict.X86_64.readStored _ _ _)
      (fun x hx => aside _ _ (loan.2.1 x hx)) (fun n => aside _ _ loan.1 n _)

end Libp2p.YamuxEmit.X86_64
