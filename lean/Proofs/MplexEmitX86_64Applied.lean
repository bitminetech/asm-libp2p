import Proofs.MplexEmitX86_64Space
import Models.MplexEmitX86_64Loan
import Proofs.MplexEmitReceipts
namespace Libp2p.MplexEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem applied {r : Rights} {s t : Cpu} {P : Word → Prop} {v : Invocation} {m : Mem}
    (child : Child r v s t) (loan : Borrowed P v s)
    (same : Agree P m s.mem) (mem : ResultMemory v s t) :
    Agree P (updated (writer v.buffers) v m) t.mem := by
  have args := child.1
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with

  | header val => exact same.chain (childWrites child mem loan)
  | consume res part =>
    have pa : s.regs.rdi = a.state := args.2.2.2.2.1
    have pb : s.regs.rsi = a.args := args.2.2.2.2.2.1
    have pd : s.regs.rdx = (a.output+res) &&& (-8) := args.2.2.2.2.2.2 _ _ rfl
    have copied := takeAgreement s a part (chunk_takeBase base) pa pb same (privateOf loan.2.2.1)
      (by
        intro j hj
        exact (same _ (loan.2.2.2 j hj)).symm)
    rw [pd] at copied
    rw [mem]
    exact copied

end Libp2p.MplexEmit.X86_64
