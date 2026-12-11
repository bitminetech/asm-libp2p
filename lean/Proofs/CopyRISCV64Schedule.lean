import Proofs.CopyRISCV64LocalPath

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

private def resultValue {α ε : Type} : EStateM.Result ε Machine α → Option α
  | .ok value _ => some value
  | .error _ _ => none

private theorem readReg_value {s t : Machine} (same : s.regs = t.regs)
    (r : Register) (convert : RegisterType r → Word) :
    resultValue (((do let v ← LeanRV64D.readReg r; pure (convert v)) : SailM Word).run s) =
      resultValue (((do let v ← LeanRV64D.readReg r; pure (convert v)) : SailM Word).run t) := by
  unfold LeanRV64D.readReg PreSail.readReg
  simp only [run_bind]
  have getS : (get : SailM Machine).run s = .ok s s := rfl
  have getT : (get : SailM Machine).run t = .ok t t := rfl
  rw [getS, getT]
  simp only [same]
  cases t.regs.get? r <;> rfl

private theorem rX_value {s t : Machine} (same : s.regs = t.regs) (reg : regidx) :
    resultValue ((rX_bits reg).run s) = resultValue ((rX_bits reg).run t) := by
  cases reg with
  | Regidx idx =>
    change resultValue ((rX (.Regno (Sail.BitVec.toNatInt idx).toNat)).run s) =
      resultValue ((rX (.Regno (Sail.BitVec.toNatInt idx).toNat)).run t)
    generalize (Sail.BitVec.toNatInt idx).toNat = num
    unfold rX
    dsimp only
    split <;> first | rfl | exact readReg_value same _ _

theorem observation_peers (s : Machine) (base : Address) (i : Index) (peers : List Peer) :
    observation base i (applyPeers s peers) = observation base i s := by
  unfold observation accessAt
  split
  · rename_i offset reg _ _ width _
    have values := rX_value (applyPeers_regs s peers) reg
    cases resultA : (rX_bits reg).run (applyPeers s peers) <;>
      cases resultB : (rX_bits reg).run s <;>
      simp only [resultA, resultB, resultValue, reduceCtorEq, Option.some.injEq] at values ⊢ <;>
      first | contradiction | rfl | simp only [values]
  · rename_i _ _ reg _ _
    have values := rX_value (applyPeers_regs s peers) reg
    cases resultA : (rX_bits reg).run (applyPeers s peers) <;>
      cases resultB : (rX_bits reg).run s <;>
      simp only [resultA, resultB, resultValue, reduceCtorEq, Option.some.injEq] at values ⊢ <;>
      first | contradiction | rfl | simp only [values]
  · rfl

def ClosedStep (p : Placement) (base target : Address) (inputs : List Region) (output : Region)
    (i : Index) (event : Event) (s t : Machine) : Prop :=
  sitePC base i ≠ target ∧
    ∀ peers : List Peer, SafeBatch p base inputs output peers →
      Fetched base i (applyPeers s peers) (applyPeers t peers) ∧
      observation base i (applyPeers s peers) = event

inductive ClosedRun (p : Placement) (base target : Address) (inputs : List Region) (output : Region) :
    List Index → List Event → Machine → Machine → Prop where
  | stop {s : Machine} : s.regs.get? .PC = some target → ClosedRun p base target inputs output [] [] s s
  | step {i : Index} {indices : List Index} {event : Event} {events : List Event} {s t u : Machine} :
    ClosedStep p base target inputs output i event s t →
    ClosedRun p base target inputs output indices events t u →
    ClosedRun p base target inputs output (i :: indices) (event :: events) s u

theorem LocalRun.close {p : Placement} {base target : Address} {inputs : List Region}
    {output : Region} {indices : List Index} {s t : Machine}
    (walk : LocalRun p base inputs output indices s t) (returned : t.regs.get? .PC = some target)
    (outside : ∀ i : Index, sitePC base i ≠ target) :
    ∃ events, ClosedRun p base target inputs output indices events s t ∧
      Observed base indices events s t := by
  induction walk with
  | done => exact ⟨[], .stop returned, .done _⟩
  | @step i tail s next t one _ ih =>
    obtain ⟨events, closed, observed⟩ := ih returned
    have localStep : ClosedStep p base target inputs output i (observation base i s) s next :=
      ⟨outside i, fun peers valid => ⟨one.2 peers valid, observation_peers s base i peers⟩⟩
    exact ⟨_, .step localStep closed, .step one.1 observed⟩

theorem LocalAccess.close {p : Placement} {base target : Address} {inputs : List Region}
    {output : Region} {indices : List Index} {accesses : List DataAccess} {s t : Machine}
    (walk : LocalAccess p base inputs output indices accesses s t) (returned : t.regs.get? .PC = some target)
    (outside : ∀ i : Index, sitePC base i ≠ target) :
    ∃ events, ClosedRun p base target inputs output indices events s t ∧
      Observed base indices events s t ∧ events.flatMap Prod.snd = accesses := by
  obtain ⟨events, closed, observed⟩ := walk.path.close returned outside
  obtain ⟨original, trace, exactAccess⟩ := walk.trace
  exact ⟨events, closed, observed, (congrArg (List.flatMap Prod.snd) (observed.unique trace).1).trans exactAccess⟩

inductive Scheduled (base target : Address) :
    List (List Peer) → List Index → List Event → Machine → Machine → Prop where
  | done {s : Machine} (group : List Peer) :
    (applyPeers s group).regs.get? .PC = some target →
    Scheduled base target [group] [] [] s (applyPeers s group)
  | step {i : Index} {indices : List Index} {event : Event} {events : List Event}
      {s t u : Machine} {group : List Peer} {groups : List (List Peer)} :
    sitePC base i ≠ target → Fetched base i (applyPeers s group) t →
    observation base i (applyPeers s group) = event →
    Scheduled base target groups indices events t u →
    Scheduled base target (group :: groups) (i :: indices) (event :: events) s u

theorem SafeBatch.append {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {a b : List Peer} (first : SafeBatch p base inputs output a) (second : SafeBatch p base inputs output b) :
    SafeBatch p base inputs output (a ++ b) := by
  intro peer mem
  rcases List.mem_append.mp mem with left | right
  · exact first peer left
  · exact second peer right

theorem ClosedRun.schedule {p : Placement} {base target : Address} {inputs : List Region}
    {output : Region} {indices : List Index} {events : List Event} {s t : Machine}
    (run : ClosedRun p base target inputs output indices events s t)
    (earlier : List Peer) (groups : List (List Peer))
    (size : groups.length = indices.length + 1)
    (earlierSafe : SafeBatch p base inputs output earlier)
    (safe : SafeBatch p base inputs output groups.flatten) :
    Scheduled base target groups indices events (applyPeers s earlier) (applyPeers t (earlier ++ groups.flatten)) := by
  induction run generalizing earlier groups with
  | stop pc =>
    cases groups with
    | nil => simp at size
    | cons group remain =>
      have zero : remain.length = 0 := by change remain.length + 1 = 1 at size; omega
      have empty := List.length_eq_zero_iff.mp zero
      subst remain
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil, applyPeers_append]
      refine .done group ?_
      rw [applyPeers_regs, applyPeers_regs]
      exact pc
  | step localStep rest ih =>
    cases groups with
    | nil => simp at size
    | cons group groups =>
      simp only [List.length_cons] at size
      have groupSafe : SafeBatch p base inputs output group :=
        fun peer mem => safe peer (List.mem_append_left _ mem)
      have laterSafe : SafeBatch p base inputs output groups.flatten :=
        fun peer mem => safe peer (List.mem_append_right _ mem)
      have joined := earlierSafe.append groupSafe
      obtain ⟨step, obs⟩ := localStep.2 (earlier ++ group) joined
      rw [applyPeers_append] at step obs
      have tail := ih (earlier ++ group) groups (by omega) joined laterSafe
      simp only [List.flatten_cons, ← List.append_assoc]
      exact .step localStep.1 step obs tail

end Libp2p.Copy.RISCV64
