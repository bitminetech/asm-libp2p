import Proofs.OnStreamCloseX86_64Ready
import Proofs.PeerEvictX86_64Setup
import Models.CandidatesX86_64Trace
import Proofs.CandidatesX86_64Data
namespace Libp2p.Candidates.X86_64
open X86 hiding Region
open PeerRelease.X86_64 (Rights)
open VarintPut.X86_64 (Observation Region)
open PeerEvict.X86_64 (Stable asRegion readStored)
open SeenFind (subrange AtByte)
set_option maxRecDepth 20000
set_option maxHeartbeats 2600000
set_option linter.unusedSimpArgs false

variable {r : Rights} {b : Val} {s t u : Cpu} {q : Request} {m n : Mem}

theorem below (a b : Val) (f : Flags) :
    Cc.eval .b (Flags.sub .q a b f) = decide (a < b) := by
  rw [PeerEvict.X86_64.carry]; rfl

theorem aboveEq (a b : Val) (f : Flags) :
    Cc.eval .ae (Flags.sub .q a b f) = !decide (a < b) := by
  change (!Cc.eval .b (Flags.sub .q a b f)) = _
  rw [below]

theorem runPhase {xs : List (Fin 86)} {es : List Observation} {post : Cpu → Prop}
    (e : Boundary r b s q) (h : Located b t xs ∧ trace t xs = es ∧
      (∀ x ∈ es, permits r x) ∧ post (roll t xs)) :
    ∃ u, Segment r b t es u ∧ post u := by
  obtain ⟨l,tr,ok,fin⟩ := h
  have run := l.run e.code (by rw [tr];exact ok)
  rw [tr] at run
  exact ⟨_,run,fin⟩


def Frame (b : Word) (s t : Cpu) (q : Request) (m : Mem) (p : Word) (i j : Nat) :=
  t.rip = b+p ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp ∧
  ptr t = ptr s ∧ arg t = arg s ∧ peers t = peer (peers s) i ∧ column t = entry (column s) q i ∧
  t.regs.r8 = word i ∧ t.regs.r9 = word j ∧ t.mem = m ∧ Kept s t

theorem neFlag (f : Flags) (a b : Val) :
    Cc.eval .ne (Flags.sub .q a b f) = !decide (a = b) := by
  change (!Cc.eval .e (Flags.sub .q a b f)) = _
  rw [OnStreamClose.X86_64.eqFlag]


theorem logic_e (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .e (Flags.logic .q a af f) = decide (a = 0#64) := by
  simp only [Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, ShellSize.X86_64.trunc_quad]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  rfl

theorem logic_ne (f : Flags) (af : Bool) (a : Val) :
    Cc.eval .ne (Flags.logic .q a af f) = !decide (a = 0#64) := by
  change (!Cc.eval .e (Flags.logic .q a af f)) = _
  rw [logic_e]

end Libp2p.Candidates.X86_64
