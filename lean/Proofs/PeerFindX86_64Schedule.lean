import Proofs.PeerFindX86_64Locality
import Models.PeerFindX86_64Schedule

namespace Libp2p.ByteComparison.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch)
open ByteEquality.X86_64 (Peer Spares)

private theorem peerFind_fetch_patch {base : Val} {s t : Cpu} {w : Peer}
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

private theorem ObservedStep.peerFind_patch {base : Val} {s t : Cpu} {o : Observation}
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
      (peerFind_fetch_patch initial code).trans fetched, rfl⟩, steprel⟩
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

end Libp2p.ByteComparison.X86_64

namespace Libp2p.PeerFind.X86_64
open X86
open VarintPut.X86_64 (Observation RelatedPatch ReadEq StateEq applyStateWrites)
open ByteEquality.X86_64 (Peer Spares)
set_option maxRecDepth 6000

open VarintPut.X86_64 (applyStateWrites_append)

private theorem inner_append {base stop : Val} {s t u : Cpu} {events tail : List Observation}
    (run : ByteComparison.X86_64.FirstReturn (compareAt base) stop events s t)
    (rest : Execution base tail t u) : Execution base (events ++ tail) s u := by
  induction run with
  | done => exact rest
  | next _ one _ ih => exact .next (.inner one) (ih rest)

theorem Run.execution {base : Val} {s t : Cpu} {events : List Observation}
    (run : Run base events s t) : Execution base events s t := by
  induction run with
  | done => exact .done _
  | wrapper i pc live loaded _ ih => exact .next (.wrapper i pc live loaded) ih
  | comparator cmp _ ih => exact inner_append cmp ih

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

private theorem Retired.patch {base : Val} {s t : Cpu} {o : Observation}
    (one : Retired base o s t) {w : Peer} (code : SparesCode base w) (data : Spares w o)
    {s' : Cpu} (initial : RelatedPatch s s' w.1 w.2) :
    ∃ t', Retired base o s' t' ∧ RelatedPatch t t' w.1 w.2 := by
  have samePC := congrArg Cpu.rip initial.1
  have sameLive := congrArg Cpu.ms initial.1
  cases one with
  | wrapper i pc live fetched =>
    have hi : i.val < instructions.length := i.isLt
    have valid : instructions[i.val]! ∈ instructions := by
      rw [show instructions[i.val]! = instructions[i.val] from by simp only [getElem!_pos, hi]]
      exact List.getElem_mem hi
    have steprel := stepPatch _ valid initial live data
    have seen : observe s' instructions[i.val]! = observe s instructions[i.val]! :=
      (congrArg (fun state => observe state instructions[i.val]!) initial.1).trans (observe_mem _ _ _)
    exact ⟨_, seen ▸ .wrapper i (samePC.trans pc) (sameLive.trans live)
      ((fetch_patch initial code).trans fetched), steprel⟩
  | inner raw =>
    obtain ⟨t', one', rel⟩ := raw.peerFind_patch code.2 data initial
    exact ⟨t', .inner one', rel⟩

theorem Execution.patch {base : Val} {s t : Cpu} {events : List Observation}
    (run : Execution base events s t) (w : Peer) (code : SparesCode base w)
    (data : ∀ e ∈ events, Spares w e) {s' : Cpu}
    (initial : RelatedPatch s s' w.1 w.2) :
    ∃ t', Execution base events s' t' ∧ RelatedPatch t t' w.1 w.2 := by
  induction run generalizing s' with
  | done _ => exact ⟨s', .done _, initial⟩
  | next one _ ih =>
    obtain ⟨u, patched, relate⟩ := one.patch code (data _ List.mem_cons_self) initial
    obtain ⟨v, run, final⟩ := ih (fun e member => data e (List.mem_cons_of_mem _ member)) relate
    exact ⟨v, .next patched run, final⟩

theorem Execution.patches {base : Val} {s t : Cpu} {events : List Observation}
    (run : Execution base events s t) (writes : List Peer)
    (code : ∀ w ∈ writes, SparesCode base w) (data : ∀ w ∈ writes, ∀ e ∈ events, Spares w e) :
    ∃ t', Execution base events (applyStateWrites s writes) t' ∧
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

theorem Execution.schedule {base : Val} {s t : Cpu} {events : List Observation}
    (run : Execution base events s t) (slots : List (List Peer))
    (number : slots.length = events.length + 1)
    (code : ∀ w ∈ slots.flatten, SparesCode base w)
    (data : ∀ w ∈ slots.flatten, ∀ e ∈ events, Spares w e) :
    ∃ t', Scheduled base slots events s t' ∧ StateEq (applyStateWrites t slots.flatten) t' := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done _ =>
      cases slots with
      | nil => simp at number
      | cons last later =>
        have noLater : later = [] := List.length_eq_zero_iff.mp (by simpa using number)
        subst later
        exact ⟨_, .done _ last, by simpa using StateEq.refl (applyStateWrites s last)⟩
  | cons e rest ih =>
    cases slots with
    | nil => simp at number
    | cons first later =>
      have firstCode (w : Peer) (member : w ∈ first) := code w (by simp [member])
      have firstData (w : Peer) (member : w ∈ first) := data w (by simp [member])
      obtain ⟨a, patched, frame⟩ := run.patches first firstCode firstData
      cases patched with
      | next one remaining =>
        have laterLength : later.length = rest.length + 1 := by simpa using number
        obtain ⟨t', scheduled, related⟩ := ih remaining later laterLength
          (fun w h => code w (by simp [h]))
          (fun w h o ho => data w (by simp [h]) o (List.mem_cons_of_mem _ ho))
        refine ⟨t', .next one scheduled, ?_⟩
        simpa only [List.flatten_cons, applyStateWrites_append] using
          (frame.writes later.flatten).trans related

#print axioms Execution.schedule

end Libp2p.PeerFind.X86_64
