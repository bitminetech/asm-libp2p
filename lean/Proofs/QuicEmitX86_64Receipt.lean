import Proofs.PeerEvictX86_64Memory
import Models.QuicEmitX86_64Loan
import Proofs.QuicEmitX86_64Space
namespace Libp2p.QuicEmit.X86_64
open X86
open VarintPut.X86_64 (Region Observation)
open PeerRelease.X86_64 (Rights)

attribute [local instance] stream_handlePlacement
attribute [local instance] qresetPlacement


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem received {r : Rights} {s t : Cpu} {P : Word → Prop} {v : Invocation}
    (child : Child r v s t) (loan : Borrowed P v s)
    (mem : ResultMemory v s t) :
    reply v (read t.mem) ((third v).getD 0) := by
  obtain ⟨args,entry,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with
  | reset | consume => trivial

  | reserve val =>
    intro fits
    have d : s.regs.rdx = a.args+16 := args.2.2.2.2.2.2 _ rfl
    change read t.mem (a.args+16) = word val.offset
    rw [← d,mem]
    unfold QEvent.X86_64.referenceMemory QEvent.reference
    rw [if_pos fits]
    exact PeerEvict.X86_64.readStored _ _ _
  | handle =>
    have d : s.regs.rdx = stack+48 := args.2.2.2.2.2.2 _ rfl
    change read t.mem (stack+48) = q.tag
    rw [← d]
    exact mem.2.trans (congrArg (StreamHandle.expected q.pick) loan.2.2)
  | room hd =>
    have input : s.regs.rsi = a.args := args.2.2.2.2.2.1
    change read t.mem a.args = QRoom.reference hd
    rw [← input,mem]
    exact (PeerEvict.X86_64.readStored _ _ _).trans (congrArg ShellRoom.reference entry.2)

end Libp2p.QuicEmit.X86_64
