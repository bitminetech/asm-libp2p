import Proofs.MplexEmitARM64Space
import Models.MplexEmitARM64Loan
import Proofs.MplexEmitReceipts
namespace Libp2p.MplexEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem applied {s t : State} {P : Word → Prop} {v : Invocation} {m : Memory}
    (child : Child v s t) (loan : Borrowed P v s)
    (same : Agree P m s.mem) (mem : ResultMemory v s t) :
    Agree P (updated (writer v.buffers) v m) t.mem := by
  have args := child.1
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with

  | header val => exact same.chain (childWrites child mem loan)
  | consume res part =>
    have pa : s.readReg64 .x0 = a.state := args.2.2.2.2.1
    have pb : s.readReg64 .x1 = a.args := args.2.2.2.2.2.1
    have pd : s.readReg64 .x2 = (a.output+res) &&& (-8) := args.2.2.2.2.2.2 _ _ rfl
    have copied := takeAgreement s a part pa pb same (privateOf loan.2.1)
      (privateOf loan.2.2.1) (by
        intro j hj
        simp only [Memory.read8,same _ (loan.2.2.2 j hj)])
    rw [pd] at copied
    rw [mem]
    exact copied

end Libp2p.MplexEmit.ARM64
