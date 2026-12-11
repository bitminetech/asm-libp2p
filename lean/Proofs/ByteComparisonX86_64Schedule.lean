import Proofs.ByteComparisonX86_64Locality

namespace Libp2p.ByteComparison.X86_64

open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites applyStateWrites_append)
open ByteEquality.X86_64 (Peer Spares)

def SparesCode (base : Val) (w : Peer) : Prop :=
  (∀ i < x86Bytes.length, base + BitVec.ofNat 64 i ≠ w.1) ∧
  ByteEquality.X86_64.SparesImage (callee base) w

inductive Scheduled (base stop : Val) : List (List Peer) → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) : s.rip = stop →
      Scheduled base stop [last] [] s (applyStateWrites s last)
  | next {s u t : Cpu} {first : List Peer} {later : List (List Peer)} {e : Observation}
      {events : List Observation} :
      (applyStateWrites s first).rip ≠ stop →
      ObservedStep base e (applyStateWrites s first) u →
      Scheduled base stop later events u t →
      Scheduled base stop (first :: later) (e :: events) s t

private theorem fetch_patch {base : Val} {s t : Cpu} {w : Peer}
    (rel : RelatedPatch s t w.1 w.2) (outside : SparesCode base w) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip rel.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [rel.2, Mem.read_write_ne _ _ _ _ (outside.1 i (List.mem_range.mp member))]
  unfold fetch
  rw [pc, bytes]

private theorem ObservedStep.patch {base : Val} {s t : Cpu} {o : Observation}
    (one : ObservedStep base o s t) {w : Peer} (code : SparesCode base w) (data : Spares w o)
    {s' : Cpu} (initial : RelatedPatch s s' w.1 w.2) :
    ∃ t', ObservedStep base o s' t' ∧ RelatedPatch t t' w.1 w.2 := by
  have samePC := congrArg Cpu.rip initial.1
  have sameLive := congrArg Cpu.ms initial.1
  cases one with
  | @wrapper i _ _ raw =>
    obtain ⟨pc, live, fetched, rfl⟩ := raw
    have steprel := stepPatch i initial live data
    have seen : observe s' instructions[i.val]! = observe s instructions[i.val]! :=
      (congrArg (fun state => observe state instructions[i.val]!) initial.1).trans (observe_mem _ _ _)
    exact ⟨_, seen ▸ .wrapper ⟨samePC.trans pc, sameLive.trans live,
      (fetch_patch initial code).trans fetched, rfl⟩, steprel⟩
  | @callee i _ _ raw =>
    cases raw with
    | exec pc live fetched =>
      have steprel := ByteEquality.X86_64.stepPatch i initial live data
      have seen : ByteEquality.X86_64.observe s' ByteEquality.X86_64.instructions[i.val]! =
          ByteEquality.X86_64.observe s ByteEquality.X86_64.instructions[i.val]! :=
        (congrArg (fun state => ByteEquality.X86_64.observe state ByteEquality.X86_64.instructions[i.val]!)
          initial.1).trans (ByteEquality.X86_64.observe_mem _ _ _)
      exact ⟨_, seen ▸ .callee (.exec (samePC.trans pc) (sameLive.trans live)
        ((ByteEquality.X86_64.fetch_patch initial code.2).trans fetched)), steprel⟩

theorem FirstReturn.patch {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn base stop events s t) (w : Peer) (code : SparesCode base w)
    (data : ∀ e ∈ events, Spares w e) {s' : Cpu}
    (initial : RelatedPatch s s' w.1 w.2) :
    ∃ t', FirstReturn base stop events s' t' ∧ RelatedPatch t t' w.1 w.2 := by
  induction run generalizing s' with
  | done _ ret => exact ⟨s', .done _ ((congrArg Cpu.rip initial.1).trans ret), initial⟩
  | next before one _ ih =>
    obtain ⟨u, patched, relate⟩ := one.patch code (data _ List.mem_cons_self) initial
    obtain ⟨v, run, final⟩ := ih (fun e member => data e (List.mem_cons_of_mem _ member)) relate
    have before' : s'.rip ≠ stop := fun h => before ((congrArg Cpu.rip initial.1).symm.trans h)
    exact ⟨v, .next before' patched run, final⟩

theorem FirstReturn.patches {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn base stop events s t) (writes : List Peer)
    (code : ∀ w ∈ writes, SparesCode base w) (data : ∀ w ∈ writes, ∀ e ∈ events, Spares w e) :
    ∃ t', FirstReturn base stop events (applyStateWrites s writes) t' ∧
      StateEq (applyStateWrites t writes) t' := by
  induction writes generalizing s t with
  | nil => exact ⟨t, run, StateEq.refl t⟩
  | cons w later ih =>
    obtain ⟨a, patched, related⟩ :=
      run.patch w (code w List.mem_cons_self) (data w List.mem_cons_self)
        (s' := {s with mem := s.mem.write w.1 w.2}) ⟨rfl, fun _ => rfl⟩
    obtain ⟨t', laterRun, same⟩ := ih patched (fun p h => code p (List.mem_cons_of_mem _ h))
      (fun p h => data p (List.mem_cons_of_mem _ h))
    have stable : StateEq {t with mem := t.mem.write w.1 w.2} a := related
    exact ⟨t', laterRun, (stable.writes later).trans same⟩

theorem FirstReturn.schedule {base stop : Val} {s t : Cpu} {events : List Observation}
    (run : FirstReturn base stop events s t) (slots : List (List Peer))
    (number : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, SparesCode base w)
    (data : ∀ w ∈ slots.flatten, ∀ e ∈ events, Spares w e) :
    ∃ t', Scheduled base stop slots events s t' ∧ StateEq (applyStateWrites t slots.flatten) t' := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done _ ret =>
      cases slots with
      | nil => simp at number
      | cons last later =>
        have noLater : later = [] := List.length_eq_zero_iff.mp (by simpa using number)
        subst later
        exact ⟨_, .done _ last ret, by simpa using StateEq.refl (applyStateWrites s last)⟩
  | cons e rest ih =>
    cases slots with
    | nil => simp at number
    | cons first later =>
      have firstCode (w : Peer) (member : w ∈ first) := code w (by simp [member])
      have firstData (w : Peer) (member : w ∈ first) := data w (by simp [member])
      obtain ⟨a, patched, frame⟩ := run.patches first firstCode firstData
      cases patched with
      | next before one remaining =>
        have laterLength : later.length = rest.length + 1 := by simpa using number
        obtain ⟨t', scheduled, related⟩ := ih remaining later laterLength
          (fun w h => code w (by simp [h]))
          (fun w h o ho => data w (by simp [h]) o (List.mem_cons_of_mem _ ho))
        refine ⟨t', .next before one scheduled, ?_⟩
        simpa only [List.flatten_cons, applyStateWrites_append] using
          (frame.writes later.flatten).trans related

#print axioms FirstReturn.schedule

end Libp2p.ByteComparison.X86_64
