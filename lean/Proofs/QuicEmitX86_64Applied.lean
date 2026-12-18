import Proofs.QuicEmitX86_64Receipt
import Proofs.QuicEmitReceipts
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem applied {r : Rights} {s t : Cpu} {P : Word → Prop} {v : Invocation} {m : Mem}
    (child : Child r v s t) (loan : Borrowed P v s)
    (same : Agree P m s.mem) (mem : ResultMemory v s t) :
    Agree P (updated (writer v.buffers) v m) t.mem := by
  obtain ⟨args,_,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with

  | reset val =>
    have h := resetAgreement s a val (qresetBase base) same (fun j hj => privateOf (loan j hj))
    have pa : s.regs.rdi = a.events q := args.2.2.2.2.1

    rw [pa] at h
    rw [mem]
    exact h
  | reserve val =>
    have h := reserveAgreement s a val same (privateOf loan)
    have pa : s.regs.rdi = a.events q := args.2.2.2.2.1
    rw [pa] at h
    rw [mem]
    exact h
  | handle =>
    rw [mem.1]
    exact handleAgreement s (stream_handleBase base) q same (privateOf loan.1)
      (fun j hj => privateOf (loan.2.1 j hj))
  | room hd =>
    rw [mem]
    exact same.localStore (privateOf loan) _
  | consume res part =>
    have pa : s.regs.rdi = a.state := args.2.2.2.2.1
    have pb : s.regs.rsi = a.args := args.2.2.2.2.2.1
    have pd : s.regs.rdx = a.body q res := args.2.2.2.2.2.2 _ rfl
    have copied := takeAgreement s a part (chunk_takeBase base) pa pb same (privateOf loan.1)
      (by
        intro j hj
        exact (same _ (loan.2 j hj)).symm)
    rw [pd] at copied
    rw [mem]
    exact copied

end Libp2p.QuicEmit.X86_64
