import Proofs.ByteEqualityX86_64Locality
import Proofs.ByteEqualityX86_64Call
import Models.ZeroX86_64Trace

namespace Libp2p.ByteEquality.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq
  applyStateWrites applyStateWrites_append)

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

end Libp2p.ByteEquality.X86_64
