import Proofs.QuicEmitARM64Agree
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {P : Word → Prop} {m n : Memory}

def Private (P : Word → Prop) (b : Word) :=
  ∀ z v, Agree P z (Memory.write64 z b v)

theorem Agree.localStore (h : Agree P m n) {x : Word} (loc : Private P x) (v : Word) :
    Agree P m (Memory.write64 n x v) := h.chain (loc n v)

theorem reserveAgreement (s : State) (a : Addresses) (r : QEvent.Reservation)
    (h : Agree P m s.mem) (localOut : Private P (QEvent.ARM64.outputAddr s)) :
    Agree P (reserved (writer a) (s.readReg64 .x0) r m)
      (QEvent.ARM64.referenceMemory s r) := by
  unfold reserved QEvent.ARM64.referenceMemory QEvent.reference
  by_cases fit : r.enough
  · rw [if_pos fit,if_pos fit]
    have x := (h.publish a (s.readReg64 .x0) r).localStore localOut (word r.offset)
    simpa only [publish,writer,QEvent.ARM64.applyChange,QEvent.ARM64.stateAddr,
      word,BitVec.ofNat_add,BitVec.add_assoc] using x
  · rw [if_neg fit,if_neg fit]
    exact h

theorem resetAgreement (s : State) (a : Addresses) (r : QReset.Input)
    (h : Agree P m s.mem)
    (localStack : ∀ j, j < 8 → Private P (QReset.ARM64.slot s j)) :
    Agree P (if r.fits then
      emit (writer a) (QReset.ARM64.events s) 0 m (.reset r) else m)
      (QReset.ARM64.finalMemory s r) := by
  have saved : Agree P m (QReset.ARM64.stackWrites s r s.mem) := by
    unfold QReset.ARM64.stackWrites
    apply Agree.localStore (loc := localStack 3 (by decide))
    apply Agree.localStore (loc := localStack 2 (by decide))
    apply Agree.localStore (loc := localStack 6 (by decide))
    apply Agree.localStore (loc := localStack 5 (by decide))
    apply Agree.localStore (loc := localStack 1 (by decide))
    apply Agree.localStore (loc := localStack 0 (by decide))
    exact h
  unfold QReset.ARM64.finalMemory QReset.reference
  by_cases fit : r.fits
  · rw [if_pos fit,if_pos fit]
    have x := saved.publish a (QReset.ARM64.events s) (QReset.reservation r)
    have y := x.localStore (localStack 4 (by decide))
      (word (QRoom.headerBytes + r.header.count.toNat))
    have z := y.word ((QReset.ARM64.events s)+word (QRoom.headerBytes + r.header.count.toNat)+16) r.stream
    simpa only [emit,publish,writer,QReset.ARM64.queueWord,
      QReset.reservation,QEvent.Reservation.last,QEvent.Reservation.newCount,
      QEvent.Reservation.offset,QReset.size,word,BitVec.ofNat_add,BitVec.add_assoc] using z
  · rw [if_neg fit,if_neg fit]
    exact saved

end Libp2p.QuicEmit.ARM64
