import Proofs.PromiseDropPeerRISCV64Loop
import Proofs.PromiseDropPeerRISCV64Properties
import Proofs.PromiseDropPeerRISCV64Unique

noncomputable section
namespace Libp2p.PromiseDropPeer.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites address_offset region_contains_offset)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {c : Call} {p : Mapping} {s t u v : Machine}

theorem terminates : TerminationClaim := by
  intro c p s e
  obtain ⟨t,closed,_,rest⟩ := execution e
  exact ⟨t,closed.serial,rest.1,closed.serial.away e,fun u other =>
    Retires.unique e other closed.serial,bound c⟩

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
    obtain ⟨t,closed,post,_,_,_,st⟩ := execution e
    exact ⟨t,closed.serial,post,st⟩
  · exact ⟨by decide +kernel,terminates⟩
  · intro c p s e
    obtain ⟨t,closed,post,_,_,_,st⟩ := execution e
    refine ⟨t,closed.serial,st,?_⟩
    intro a state
    rw [post.2.1]
    exact sweep_frame e s (allRows c) a state

#print axioms equal

end Libp2p.PromiseDropPeer.RISCV64
