import Proofs.QuicEmitRISCV64Agree
noncomputable section
namespace Libp2p.QuicEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintLength.RISCV64 (patchByte patchWord)

set_option maxRecDepth 10000
set_option maxHeartbeats 2400000

variable {p : Mapping} {P : Word → Prop} {m n : Machine}

def Private (p : Mapping) (P : Word → Prop) (b : Word) :=
  ∀ z v, Agree p P z ((ChunkTake.RISCV64.storeWord p) z b v)

theorem Agree.localStore (h : Agree p P m n) {x : Word} (loc : Private p P x) (v : Word) :
    Agree p P m ((ChunkTake.RISCV64.storeWord p) n x v) := h.chain (loc n v)

theorem reserveAgreement (s : Machine) (a : Addresses) (c : QEvent.RISCV64.Call)
    (h : Agree p P m s) (localOut : Private p P (c.output)) :
    Agree p P (reserved (writer p a) (c.state) c.request m)
      (QEvent.RISCV64.resultState c p s) := by
  unfold reserved QEvent.RISCV64.resultState QEvent.reference
  by_cases fit : c.request.enough
  · rw [if_pos fit,if_pos fit]
    have x := (h.publish a (c.state) c.request).localStore localOut (word c.request.offset)
    simpa only [publish,writer,QEvent.RISCV64.Call.atState,
      ChunkTake.RISCV64.storeWord,word,BitVec.ofNat_add,BitVec.add_assoc] using x
  · rw [if_neg fit,if_neg fit]
    exact h

theorem resetAgreement (s : Machine) (a : Addresses) (c : QReset.RISCV64.Call)
    (h : Agree p P m s)
    (localStack : ∀ j, j+8 ≤ 48 → Private p P (QReset.RISCV64.Call.slot c j)) :
    Agree p P (if c.request.fits then
      emit (writer p a) (c.events) 0 m (.reset c.request) else m)
      (QReset.RISCV64.result c p s) := by
  have saved : Agree p P m (QReset.RISCV64.stackWrites c p s) := by
    unfold QReset.RISCV64.stackWrites
    apply Agree.localStore (loc := localStack 8 (by decide))
    apply Agree.localStore (loc := localStack 0 (by decide))
    apply Agree.localStore (loc := localStack 32 (by decide))
    apply Agree.localStore (loc := localStack 24 (by decide))
    apply Agree.localStore (loc := localStack 40 (by decide))
    exact h
  unfold QReset.RISCV64.result QReset.reference
  by_cases fit : c.request.fits
  · rw [if_pos fit,if_pos fit]
    have x := saved.publish a (c.events) (QReset.reservation c.request)
    have y := x.localStore (localStack 16 (by decide))
      (word (QRoom.headerBytes + c.request.header.count.toNat))
    have z := y.word ((c.events)+word (QRoom.headerBytes + c.request.header.count.toNat)+16) c.request.stream
    simpa only [emit,publish,writer,QReset.RISCV64.Call.queue,
      ChunkTake.RISCV64.storeWord,QReset.reservation,QEvent.Reservation.last,QEvent.Reservation.newCount,
      QEvent.Reservation.offset,QReset.size,word,BitVec.ofNat_add,BitVec.add_assoc] using z
  · rw [if_neg fit,if_neg fit]
    exact saved

end Libp2p.QuicEmit.RISCV64
