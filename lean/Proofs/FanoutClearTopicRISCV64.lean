import Proofs.FanoutClearTopicRISCV64Schedule
import Proofs.FanoutClearTopicRISCV64Trace
import Proofs.FanoutClearTopicRISCV64Access
import Proofs.FanoutClearTopicRISCV64Unique
import Proofs.QEventRISCV64Support
import Proofs.QEventRISCV64Interleavings

noncomputable section
namespace Libp2p.FanoutClearTopic.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation applyPeerWrites_regs put_peers)
open VarintLength.RISCV64 (applyPeerWrites patchWord mappedBytes_peers patchWord_commute_peers
  region_contains_offset view_patch_peer patchByte)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {c : Call} {p : Mapping} {s t u v : Machine} {n : Nat} {save : Fin 5 → Address}


theorem terminates : TerminationClaim := by
  intro c p s e
  obtain ⟨t,closed,_,rest⟩ := execution e
  exact ⟨t,closed.serial,rest.1,closed.serial.away e.toEntry,fun u other =>
    Retires.unique e.toEntry other closed.serial,bound c⟩

theorem equal : Equal requirements := by
  constructor
  · intro c p s e
    obtain ⟨t,closed,post,_⟩ := execution e
    exact ⟨t,closed.serial,post⟩
  · intro c p s e
    obtain ⟨t,closed,_,rest⟩ := execution e
    exact ⟨t,closed.serial,rest⟩
  · intro c p s e
    obtain ⟨t,closed,post,_⟩ := execution e
    exact ⟨t,closed.serial,accesses e,post⟩
  · exact terminates
  · intro c p s e slots size safe
    obtain ⟨t,closed,post,_⟩ := execution e
    exact ⟨t,closed.serial,post,closed.schedule slots size safe⟩
  · intro c d p q s t e f shared
    obtain ⟨u,left,_⟩ := execution e
    obtain ⟨v,right,_⟩ := execution f
    exact ⟨u,v,left.serial,right.serial,traceAgreement shared⟩
  · intro c p s e
    obtain ⟨t,closed,post,_,_,_,_,_,_,_,st⟩ := execution e
    exact ⟨t,closed.serial,post,st⟩
  · exact ⟨by decide +kernel,by decide +kernel,terminates⟩
  · intro c p s e
    obtain ⟨t,closed,post,_,_,_,_,_,_,_,st⟩ := execution e
    exact ⟨t,closed.serial,st,fun a stack state => (post.2.2 a stack).trans
      (referenceOutside e.toEntry a state (Nat.le_refl _))⟩

#print axioms equal

end Libp2p.FanoutClearTopic.RISCV64
