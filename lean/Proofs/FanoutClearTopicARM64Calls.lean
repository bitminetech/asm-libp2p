import Requirements.FanoutClearTopicARM64
import Proofs.PeerTopicAtARM64Equal
import Proofs.MplexHeaderARM64

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span Disjoint)
open VarintLength.ARM64 (ambient)

theorem Retires.append {base : Addr} {s t u : State} {left right : List Access}
    (first : Retires base left s t) (second : Retires base right t u) :
    Retires base (left ++ right) s u := by
  induction first with
  | done => exact second
  | next step _ ih => exact .next step (ih second)

theorem wrapperStep {base : Addr} {s : State} (i : Fin 33)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val) (grant : granted s instructions[i.val]!) :
    Step base s ((program base).evalInst instructions[i.val]! s) (observed s instructions[i.val]!) := by
  apply Step.wrapper i running pc _ grant
  rw [pc, getElem!_pos instructions i.val (show i.val < instructions.length from i.isLt)]
  exact fetch_instruction loaded i

theorem liftLeaf {base : Addr} {s t : State} {trace : List PeerTopicAt.ARM64.Access}
    (run : PeerTopicAt.ARM64.Retires (PeerTopicAt.ARM64.program (leaf base)) trace s t)
    (inside : ∀ o ∈ trace, Span (leaf base) 36 o.1) :
    Retires base (trace.map (leafAccess (leaf base))) s t := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.peerTopic (inside _ List.mem_cons_self) step)
      (ih (fun o atTail => inside o (List.mem_cons_of_mem _ atTail)))

theorem callLeaf {base : Addr} {s : State}
    (entry : PeerTopicAt.ARM64.Entry (leaf base) s) :
    ∃ t, Retires base ((PeerTopicAt.ARM64.callTrace (leaf base) s).map (leafAccess (leaf base))) s t ∧
      t.pc = s.readReg64 .lr ∧ t.sp = s.sp ∧ t.status = s.status ∧ t.trace = s.trace ∧
      t.mem = PeerTopicAt.ARM64.referenceMemory s ∧ ambient t = ambient s ∧
      (∀ i : BitVec 5, i ∉ [0#5, 1#5, 3#5, 4#5] → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)) := by
  obtain ⟨t, _, run, _, pc, sp, status, trace, memory, ambient, regs⟩ :=
    PeerTopicAt.ARM64.executes (leaf base) s entry
  refine ⟨t, liftLeaf run ?_, pc, sp, status, trace, memory, ambient, regs⟩
  intro o observed
  simp only [PeerTopicAt.ARM64.callTrace, List.mem_map] at observed
  obtain ⟨j, atPath, rfl⟩ := observed
  have bound : j < 9 := by simp [PeerTopicAt.ARM64.path] at atPath; omega
  exact ⟨4*j, by omega, rfl⟩

end Libp2p.FanoutClearTopic.ARM64
