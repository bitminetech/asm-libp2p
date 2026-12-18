import Proofs.YamuxEmitReceipts
import Proofs.PeerEvictARM64Memory
import Models.YamuxEmitARM64Loan
import Proofs.YamuxEmitARM64Space
namespace Libp2p.YamuxEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem readBack (m : Memory) (p : Word) (bytes : List (BitVec 8)) (i : Nat)
    (bound : bytes.length ≤ 12) (hi : i < bytes.length) :
    Memory.read8 (Memory.writeBytes m p bytes) (p+word i) = bytes[i]! := by
  induction bytes generalizing m p i with
  | nil => simp at hi
  | cons b rest ih =>
    simp only [List.length_cons] at hi bound
    rw [Memory.writeBytes]
    cases i with
    | zero =>
      have outside : ∀ j < rest.length, p ≠ p+1#64+word j := by
        intro j hj
        rw [BitVec.add_assoc,show (1#64 : Word) = word 1 from rfl,word,← BitVec.ofNat_add]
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
      have same := YamuxHeader.ARM64.writeBytes_outside (m.write8 p b) (p+1#64) p rest outside
      simp only [Memory.read8,same]
      change (m.write8 p b).read8 p = b
      simp [PeerEvict.ARM64.readByteWrite]
    | succ i =>
      have step : p+word (i+1) = p+1#64+word i := by
        rw [Nat.add_comm,word,BitVec.ofNat_add,← BitVec.add_assoc]
      rw [step,ih (Memory.write8 m p b) (p+1#64) i (by omega) (by omega)]
      rfl

theorem aside (a x : Word) (apart : Apart a x) (m : Memory) (v : Word) :
    Memory.read64 (Memory.write64 m x v) a = Memory.read64 m a := by
  have h : PeerEvict.ARM64.Stable (Contains x 8) m (m.write64 x v) :=
    (PeerEvict.ARM64.Stable.refl _ _).word (fun _ ha => ha)
  exact h.read64 (fun i hi ⟨j,eq⟩ => apart i hi j.val j.isLt eq)

theorem received {s t : State} {P : Word → Prop} {v : Invocation}
    (child : Child v s t) (loan : Borrowed P v s)
    (input : packed v (Memory.read64 s.mem) v.buffers.args)
    (mem : ResultMemory v s t) :
    reply v (Memory.read64 t.mem) t.mem.read8 := by
  obtain ⟨args,entry,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with
  | header val =>
    obtain ⟨kind,flags,id,len⟩ := input
    intro j hj
    obtain ⟨_,_,_,_,a0,a1,a2,extra⟩ := args
    obtain ⟨a3,a4⟩ := extra val rfl
    change s.readReg64 .x0 = a.args at a0
    change s.readReg64 .x1 = a.args+8 at a1
    change s.readReg64 .x2 = a.args+16 at a2
    change t.mem.read8 (a.args+32+word j) = (Header.bytes q val.header)[j]!
    rw [mem]
    unfold YamuxHeader.ARM64.referenceMemory YamuxHeader.ARM64.outputBytes
    simp only [a0,a1,a2,a3,a4,kind,flags,id,len]
    exact readBack _ _ _ _ (by exact Nat.le_refl 12) hj
  | consume pos part =>
    change t.mem.read64 (a.args+8) = ChunkTake.count part
    rw [mem]
    unfold ChunkTake.ARM64.result ChunkTake.ARM64.ptr ChunkTake.ARM64.arg HeapFree.ARM64.ptr HeapFree.ARM64.arg
    have pa : s.readReg64 .x0 = a.state := args.2.2.2.2.1
    have pb : s.readReg64 .x1 = a.args := args.2.2.2.2.2.1
    rw [pa,pb]
    exact countSlot (fun n v => PeerEvict.ARM64.readWordWrite _ _ _)
      (fun x hx => aside _ _ (loan.1 x hx)) (fun _ => rfl)

end Libp2p.YamuxEmit.ARM64
