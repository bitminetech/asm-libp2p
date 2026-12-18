import Proofs.PeerEvictARM64Memory
import Models.QuicEmitARM64Loan
import Proofs.QuicEmitARM64Space
namespace Libp2p.QuicEmit.ARM64
open Arm64
open PeerRelease.ARM64 (Contains Access Observation)

attribute [local instance] stream_handlePlacement


set_option maxRecDepth 8000
set_option maxHeartbeats 2500000

theorem received {s t : State} {P : Word → Prop} {v : Invocation}
    (child : Child v s t) (loan : Borrowed P v s)
    (mem : ResultMemory v s t) :
    reply v (Memory.read64 t.mem) ((third v).getD 0) := by
  obtain ⟨args,entry,_⟩ := child
  obtain ⟨base,back,stack,a,q,job⟩ := v
  cases job with
  | reset | consume => trivial

  | reserve val =>
    intro fits
    have d : (s.readReg64 .x2) = a.args+16 := args.2.2.2.2.2.2 _ rfl
    change Memory.read64 t.mem (a.args+16) = word val.offset
    rw [← d,mem]
    unfold QEvent.ARM64.referenceMemory QEvent.reference
    rw [if_pos fits]
    exact PeerEvict.ARM64.readWordWrite _ _ _
  | handle =>
    have d : (s.readReg64 .x2) = a.args+8 := args.2.2.2.2.2.2 _ rfl
    change Memory.read64 t.mem (a.args+8) = q.tag
    rw [← d]
    exact mem.2.trans (congrArg (StreamHandle.expected q.pick) loan.2.2)
  | room hd =>
    have input : s.readReg64 .x1 = a.args := args.2.2.2.2.2.1
    change Memory.read64 t.mem a.args = QRoom.reference hd
    rw [← input,mem]
    exact (PeerEvict.ARM64.readWordWrite _ _ _).trans (congrArg ShellRoom.reference entry.2)

end Libp2p.QuicEmit.ARM64
