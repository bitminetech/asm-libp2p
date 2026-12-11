import Proofs.ByteComparisonX86_64ABI

namespace Libp2p.ByteComparison.X86_64

open X86
open VarintPut.X86_64 (Observation)
open VarintLength.X86_64 (ambient)
open ByteEquality.X86_64 (Saves descriptor)

inductive ObservedStep (base : Val) : Observation → Cpu → Cpu → Prop where
  | wrapper {i : Site} {s t} : StepAt base i s t → ObservedStep base (observe s instructions[i.val]!) s t
  | callee {i : ByteEquality.X86_64.Site} {s t} : ByteEquality.X86_64.StepAt (callee base) i s t →
      ObservedStep base (ByteEquality.X86_64.observe s ByteEquality.X86_64.instructions[i.val]!) s t

inductive FirstReturn (base stop : Val) : List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) : s.rip = stop → FirstReturn base stop [] s s
  | next {e es s t u} : s.rip ≠ stop → ObservedStep base e s t → FirstReturn base stop es t u →
      FirstReturn base stop (e :: es) s u

def wrapperLog : List Site → Cpu → List Observation
  | [], _ => []
  | i :: rest, s => observe s instructions[i.val]! :: wrapperLog rest (step instructions[i.val]! s)

theorem Run.first {base stop : Val} {s t u : Cpu} {sites : List Site} (run : Run base sites s t)
    (outside : ∀ i, stop ≠ sitePC base i)
    {es : List Observation} (tail : FirstReturn base stop es t u) :
    FirstReturn base stop (wrapperLog sites s ++ es) s u := by
  induction run with
  | refl => exact tail
  | next one _ ih =>
    have notStop := fun h => (outside _) ((Eq.symm h).trans one.1)
    have stepObserved := ObservedStep.wrapper one
    obtain ⟨_, _, _, rfl⟩ := one
    exact .next notStop stepObserved (ih tail)

private theorem callee_first {base stop localStop : Val} {s t u : Cpu}
    {sites : List ByteEquality.X86_64.Site} {first last : List Observation}
    (run : ByteEquality.X86_64.Observed (callee base) localStop sites first s t)
    (outside : ∀ i, stop ≠ ByteEquality.X86_64.sitePC (callee base) i)
    (tail : FirstReturn base stop last t u) :
    FirstReturn base stop (first ++ last) s u := by
  induction run with
  | done => exact tail
  | next pc live _ fetched _ ih =>
    exact .next (fun h => (outside _) (h.symm.trans pc)) (.callee (.exec pc live fetched)) (ih tail)

theorem ObservedStep.saves {base : Val} {s t : Cpu} {e} (one : ObservedStep base e s t) :
    Saves s t := by
  cases one with
  | @wrapper i _ _ raw =>
    obtain ⟨_, live, _, rfl⟩ := raw
    exact stepSaves s live i
  | @callee i _ _ raw =>
    cases raw with
    | exec _ live _ => exact ByteEquality.X86_64.stepSaves s live i

theorem ObservedStep.ambient {base : Val} {s t : Cpu} {e} (one : ObservedStep base e s t) :
    ambient t = ambient s := by
  cases one with
  | @wrapper i _ _ raw =>
    obtain ⟨_, live, _, rfl⟩ := raw
    exact stepAmbient s live i
  | @callee i _ _ raw =>
    cases raw with
    | exec _ live _ => exact ByteEquality.X86_64.stepAmbient s live i

theorem FirstReturn.saves {base stop : Val} {s t : Cpu} {events}
    (run : FirstReturn base stop events s t) : Saves s t := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | next _ node _ later => exact ByteEquality.X86_64.Saves.trans node.saves later

theorem FirstReturn.ambient {base stop : Val} {s t : Cpu} {events}
    (run : FirstReturn base stop events s t) : ambient t = ambient s := by
  induction run with
  | done => rfl
  | next _ node _ later => exact later.trans node.ambient

def ABI (s t : Cpu) : Prop :=
  t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ Saves s t ∧ ambient t = ambient s

def callsLeaf (s : Cpu) : Bool := decide ((descriptor s).count = rightLength s)

theorem invocation {base : Val} {s : Cpu} (entry : Entry base s) :
    ∃ t events, FirstReturn base (returnAddress s) events s t ∧ ABI s t ∧
      t.mem = resultMemory base s (outcome s) (callsLeaf s) ∧ t.regs.rax = statusWord (outcome s) := by
  have certification : ∃ t events, FirstReturn base (returnAddress s) events s t ∧
      t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.mem = resultMemory base s (outcome s) (callsLeaf s) ∧ t.regs.rax = statusWord (outcome s) := by
    by_cases matchLen : (descriptor s).count = rightLength s
    · obtain ⟨u, v, t, front, body, back, ret, live, sp, mem, status⟩ := matched entry matchLen
      have endRun := back.first entry.outside (.done _ ret)
      have bodyRun := callee_first body entry.outsideCallee endRun
      have run := front.first entry.outside bodyRun
      have calls : callsLeaf s = true := decide_eq_true matchLen
      exact ⟨t, _, run, ret, live, sp, calls ▸ mem, status⟩
    · obtain ⟨sites, t, localRun, ret, live, sp, mem, status⟩ := unmatched entry matchLen
      have run := localRun.first entry.outside (.done _ ret)
      have calls : callsLeaf s = false := decide_eq_false matchLen
      exact ⟨t, _, run, ret, live, sp, calls ▸ mem, status⟩
  obtain ⟨t, events, run, ret, live, stack, mem, status⟩ := certification
  exact ⟨t, events, run, ⟨ret, live, stack, run.saves, run.ambient⟩, mem, status⟩

#print axioms invocation

end Libp2p.ByteComparison.X86_64
