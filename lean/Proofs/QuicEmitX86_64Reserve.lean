import Proofs.QuicEmitX86_64Agree
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {P : Word → Prop} {m n : Mem}

def Private (P : Word → Prop) (b : Word) :=
  ∀ z v, Agree P z (write z b v)

theorem Agree.localStore (h : Agree P m n) {x : Word} (loc : Private P x) (v : Word) :
    Agree P m (write n x v) := h.chain (loc n v)

theorem reserveAgreement (s : Cpu) (a : Addresses) (r : QEvent.Reservation)
    (h : Agree P m s.mem) (localOut : Private P (QEvent.X86_64.outputAddr s)) :
    Agree P (reserved (writer a) (s.regs.rdi) r m)
      (QEvent.X86_64.referenceMemory s r) := by
  unfold reserved QEvent.X86_64.referenceMemory QEvent.reference
  by_cases fit : r.enough
  · rw [if_pos fit,if_pos fit]
    have x := (h.publish a (s.regs.rdi) r).localStore localOut (word r.offset)
    simpa only [publish,writer,QEvent.X86_64.applyChange,QEvent.X86_64.stateAddr,
      word,BitVec.ofNat_add,BitVec.add_assoc] using x
  · rw [if_neg fit,if_neg fit]
    exact h

theorem resetAgreement (s : Cpu) (a : Addresses) (r : QReset.Input) (b : Word)
    (h : Agree P m s.mem)
    (localStack : ∀ j, j+8 ≤ 80 → Private P (QReset.X86_64.slot s j)) :
    Agree P (if r.fits then
      emit (writer a) (s.regs.rdi) 0 m (.reset r) else m)
      (QReset.X86_64.finalMemory b s r) := by
  have saved : Agree P m (QReset.X86_64.stackWrites b s r s.mem) := by
    unfold QReset.X86_64.stackWrites
    apply Agree.localStore (loc := localStack 0 (by decide))
    apply Agree.localStore (loc := localStack 48 (by decide))
    apply Agree.localStore (loc := localStack 40 (by decide))
    apply Agree.localStore (loc := localStack 72 (by decide))
    apply Agree.localStore (loc := localStack 64 (by decide))
    exact h
  unfold QReset.X86_64.finalMemory QReset.reference
  by_cases fit : r.fits
  · rw [if_pos fit,if_pos fit]
    have x := saved.publish a (s.regs.rdi) (QReset.reservation r)
    have y := x.localStore (localStack 56 (by decide))
      (word (QRoom.headerBytes + r.header.count.toNat))
    have z := y.word ((s.regs.rdi)+word (QRoom.headerBytes + r.header.count.toNat)+16) r.stream
    simpa only [emit,publish,writer,QReset.X86_64.queue,
      QReset.reservation,QEvent.Reservation.last,QEvent.Reservation.newCount,
      QEvent.Reservation.offset,QReset.size,word,BitVec.ofNat_add,BitVec.add_assoc] using z
  · rw [if_neg fit,if_neg fit]
    exact saved

end Libp2p.QuicEmit.X86_64
