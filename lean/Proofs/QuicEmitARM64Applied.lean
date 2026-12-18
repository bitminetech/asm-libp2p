import Proofs.QuicEmitARM64Receipt
import Proofs.QuicEmitReceipts
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem applied {s t : State} {P : Word → Prop} {v : Invocation} {m : Memory}
    (child : Child v s t) (loan : Borrowed P v s)
    (same : Agree P m s.mem) (mem : ResultMemory v s t) :
    Agree P (updated (writer v.buffers) v m) t.mem := by
  obtain ⟨args,_,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with

  | reset val =>
    have h := resetAgreement s a val same (fun j hj => privateOf (loan j hj))
    have pa : s.readReg64 .x0 = a.events q := args.2.2.2.2.1
    unfold QReset.ARM64.events at h
    rw [pa] at h
    rw [mem]
    exact h
  | reserve val =>
    have h := reserveAgreement s a val same (privateOf loan)
    have pa : s.readReg64 .x0 = a.events q := args.2.2.2.2.1
    rw [pa] at h
    rw [mem]
    exact h
  | handle =>
    rw [mem.1]
    exact handleAgreement s q same (privateOf loan.1)
      (fun j hj => privateOf (loan.2.1 j hj))
  | room hd =>
    rw [mem]
    exact same.localStore (privateOf loan) _
  | consume res part =>
    have pa : s.readReg64 .x0 = a.state := args.2.2.2.2.1
    have pb : s.readReg64 .x1 = a.args := args.2.2.2.2.2.1
    have pd : s.readReg64 .x2 = a.body q res := args.2.2.2.2.2.2 _ rfl
    have copied := takeAgreement s a part pa pb same (privateOf loan.1)
      (privateOf loan.2.1) (by
        intro j hj
        simp only [Memory.read8,same _ (loan.2.2 j hj)])
    rw [pd] at copied
    rw [mem]
    exact copied

end Libp2p.QuicEmit.ARM64
