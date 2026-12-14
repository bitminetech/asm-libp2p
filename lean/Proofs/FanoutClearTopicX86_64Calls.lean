import Requirements.FanoutClearTopicX86_64
import Proofs.PeerTopicAtX86_64Equal

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span)
open VarintLength.X86_64 (ambient)

theorem Retires.append {base : Val} {s t u : Cpu} {left right : List Event}
    (first : Retires base left s t) (second : Retires base right t u) :
    Retires base (left ++ right) s u := by
  induction first with
  | done => exact second
  | next step _ ih => exact .next step (ih second)

theorem wrapperStep {base : Val} {s : Cpu} (index : Fin 37)
    (loaded : HasImage base s.mem) (running : s.ms = none)
    (atSite : s.rip = site base index.val) :
    Step base s (step instructions[index.val]! s) (observation s instructions[index.val]!) :=
  .wrapper index running atSite (fetch_site base s index loaded atSite)

theorem liftLeaf {base : Val} {s t : Cpu} {trace : List Event}
    (run : PeerTopicAt.X86_64.Retires (leaf base) trace s t)
    (inside : ∀ o ∈ trace, Span (leaf base) 32 o.1) :
    Retires base trace s t := by
  induction run with
  | done => exact .done _
  | next step _ ih =>
    exact .next (.peerTopic (inside _ List.mem_cons_self) step)
      (ih (fun o atTail => inside o (List.mem_cons_of_mem _ atTail)))

theorem callLeaf {base : Val} {s : Cpu} (entry : PeerTopicAt.X86_64.Entry (leaf base) s) :
    ∃ t, Retires base (PeerTopicAt.X86_64.callTrace (leaf base) s) s t ∧
      t.rip = s.mem.readSize .q s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
      t.mem = PeerTopicAt.X86_64.referenceMemory s ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → t.regs.get r = s.regs.get r) ∧
      ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits := by
  obtain ⟨t, _, run, _, pc, sp, running, mem, regs, amb, oracle⟩ :=
    PeerTopicAt.X86_64.executes (leaf base) s entry
  refine ⟨t, liftLeaf run ?_, pc, sp, running, mem, regs, amb, oracle⟩
  intro o observed
  simp only [PeerTopicAt.X86_64.callTrace, List.mem_map] at observed
  obtain ⟨j, atPath, rfl⟩ := observed
  have h : j < 8 := by simp [PeerTopicAt.X86_64.path] at atPath; omega
  have bound : PeerTopicAt.X86_64.offsets[j]! < 32 := by
    have checked : ∀ k : Fin 8, PeerTopicAt.X86_64.offsets[k.val]! < 32 := by decide +kernel
    exact checked ⟨j, h⟩
  exact ⟨PeerTopicAt.X86_64.offsets[j]!, bound, rfl⟩

end Libp2p.FanoutClearTopic.X86_64
