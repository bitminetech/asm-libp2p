import Proofs.CopyX86_64Locality

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation observe observe_mem RelatedPatch ReadEq StateEq
  applyStateWrites applyStateWrites_append)

abbrev Peer := Val × BitVec 8

def Spares (w : Peer) (o : Observation) : Prop :=
  (∀ p n, o.read = some (p, n) → ∀ i < n, p + BitVec.ofNat 64 i ≠ w.1) ∧
  (∀ p n, o.write = some (p, n) → ∀ i < n, w.1 ≠ p + BitVec.ofNat 64 i)

def SparesImage (base : Val) (w : Peer) : Prop :=
  ∀ i < image.length, base + BitVec.ofNat 64 i ≠ w.1

inductive Observed (base stop : Val) : List Site → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) : s.rip = stop → Observed base stop [] [] s s
  | next {i s t tail events} :
      s.rip = sitePC base i → s.ms = none → s.rip ≠ stop →
      fetch base s = some instructions[i.val]! →
      Observed base stop tail events (step instructions[i.val]! s) t →
      Observed base stop (i :: tail) (observe s instructions[i.val]! :: events) s t

def logEvents : List Site → Cpu → List Observation
  | [], _ => []
  | i :: rest, s => observe s instructions[i.val]! ::
      logEvents rest (step instructions[i.val]! s)

theorem logEventsLength (steps : List Site) (s : Cpu) :
    (logEvents steps s).length = steps.length := by
  induction steps generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [logEvents, List.length_cons, ih]

theorem Run.logAppend {base : Val} {s t : Cpu} {front : List Site}
    (prefixRun : Run base front s t) (back : List Site) :
    logEvents (front ++ back) s = logEvents front s ++ logEvents back t := by
  induction prefixRun with
  | refl => rfl
  | next first rest ih =>
    cases first
    simp only [List.cons_append, logEvents, ih]

theorem Run.logPC {base : Val} {s t : Cpu} {steps : List Site}
    (run : Run base steps s t) :
    (logEvents steps s).map (fun e => (e.pc, e.width)) =
      steps.map (fun i => (sitePC base i, instructions[i.val]!.len)) := by
  induction run with
  | refl => rfl
  | next first rest ih =>
    cases first with
    | exec pc _ _ =>
      have atSite (u : Cpu) (k : Instr) :
          ((observe u k).pc, (observe u k).width) = (u.rip, k.len) := by
        unfold observe
        split <;> rfl
      simp only [logEvents, List.map_cons, atSite, pc, ih]

theorem Observed.events {base stop : Val} {s t : Cpu} {steps : List Site} {events : List Observation}
    (run : Observed base stop steps events s t) : events = logEvents steps s := by
  induction run with
  | done => rfl
  | next _ _ _ _ _ ih =>
    simp only [logEvents, ih]

theorem Run.observe {base stop : Val} {s t : Cpu} {steps : List Site}
    (run : Run base steps s t) (returns : t.rip = stop) (outside : ∀ i : Site, stop ≠ sitePC base i) :
    ∃ events, Observed base stop steps events s t := by
  induction run with
  | refl => exact ⟨[], .done _ returns⟩
  | next first _ ih =>
    obtain ⟨events, tail⟩ := ih returns
    cases first with
    | exec pc live fetch => exact ⟨_, .next pc live (by rw [pc]; exact (outside _).symm) fetch tail⟩

theorem fetch_patch {base : Val} {s t : Cpu} {w : Peer}
    (rel : RelatedPatch s t w.1 w.2) (outside : SparesImage base w) :
    fetch base t = fetch base s := by
  have pc := congrArg Cpu.rip rel.1
  have bytes : memoryImage base t.mem = memoryImage base s.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [rel.2, Mem.read_write_ne _ _ _ _ (outside i (List.mem_range.mp member))]
  unfold fetch
  rw [pc, bytes]

theorem Observed.patch {base stop : Val} {s t : Cpu} {steps : List Site} {events : List Observation}
    (run : Observed base stop steps events s t) (w : Peer) (code : SparesImage base w)
    (data : ∀ e ∈ events, Spares w e) {s' : Cpu}
    (initial : RelatedPatch s s' w.1 w.2) :
    ∃ t', Observed base stop steps events s' t' ∧ RelatedPatch t t' w.1 w.2 := by
  induction run generalizing s' with
  | done _ ret => exact ⟨s', .done _ ((congrArg Cpu.rip initial.1).trans ret), initial⟩
  | @next i s t tail events pc live before fetched rest ih =>
    have stepRel := stepPatch i initial live (data _ List.mem_cons_self)
    obtain ⟨t', rest', final⟩ :=
      ih (fun e h => data e (List.mem_cons_of_mem _ h)) stepRel
    have seen : observe s' instructions[i.val]! = observe s instructions[i.val]! :=
      (congrArg (fun state => observe state instructions[i.val]!) initial.1).trans (observe_mem _ _ _)
    have samePC := congrArg Cpu.rip initial.1
    have before' : s'.rip ≠ stop := fun h => before (samePC.symm.trans h)
    exact ⟨t', seen ▸ .next (samePC.trans pc) ((congrArg Cpu.ms initial.1).trans live)
      before' ((fetch_patch initial code).trans fetched) rest', final⟩

theorem Observed.patches {base stop : Val} {s t : Cpu} {steps : List Site} {events : List Observation}
    (run : Observed base stop steps events s t) (writes : List Peer)
    (code : ∀ w ∈ writes, SparesImage base w) (data : ∀ w ∈ writes, ∀ e ∈ events, Spares w e) :
    ∃ t', Observed base stop steps events (applyStateWrites s writes) t' ∧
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

inductive Scheduled (base stop : Val) : List (List Peer) → List Site → List Observation → Cpu → Cpu → Prop where
  | done (s : Cpu) (last : List Peer) : s.rip = stop →
      Scheduled base stop [last] [] [] s (applyStateWrites s last)
  | next {s u t : Cpu} {first : List Peer} {later : List (List Peer)} {i : Site}
      {tail : List Site} {events : List Observation} :
      u = applyStateWrites s first →
      u.rip = sitePC base i → u.ms = none → u.rip ≠ stop →
      fetch base u = some instructions[i.val]! →
      Scheduled base stop later tail events (step instructions[i.val]! u) t →
      Scheduled base stop (first :: later) (i :: tail) (observe u instructions[i.val]! :: events) s t

theorem Observed.schedule {base stop : Val} {s t : Cpu} {steps : List Site} {events : List Observation}
    (run : Observed base stop steps events s t) (slots : List (List Peer))
    (number : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, SparesImage base w)
    (data : ∀ w ∈ slots.flatten, ∀ e ∈ events, Spares w e) :
    ∃ t', Scheduled base stop slots steps events s t' ∧ StateEq (applyStateWrites t slots.flatten) t' := by
  induction events generalizing steps s t slots with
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
      | @next i u a tail events pc live before fetched remaining =>
        have laterLength : later.length = rest.length + 1 := by simpa using number
        obtain ⟨t', scheduled, related⟩ := ih remaining later laterLength
          (fun w h => code w (by simp [h]))
          (fun w h o ho => data w (by simp [h]) o (List.mem_cons_of_mem _ ho))
        refine ⟨t', .next rfl pc live before fetched scheduled, ?_⟩
        simpa only [List.flatten_cons, applyStateWrites_append] using
          (frame.writes later.flatten).trans related

end Libp2p.Copy.X86_64
