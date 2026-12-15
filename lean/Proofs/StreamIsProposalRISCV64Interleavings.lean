import Models.StreamIsProposalRISCV64Schedule

namespace Libp2p.StreamIsProposal.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (patchByte applyPeerWrites)

theorem applyPeerWrites_regs (s : Machine) (writes : List (Address × BitVec 8)) :
    (applyPeerWrites s writes).regs = s.regs := by
  induction writes generalizing s with
  | nil => rfl
  | cons w rest ih => exact ih (patchByte s w.1 w.2)

theorem applyPeerWrites_append (s : Machine) (a b : List (Address × BitVec 8)) :
    applyPeerWrites s (a ++ b) = applyPeerWrites (applyPeerWrites s a) b := by
  simp [applyPeerWrites, List.foldl_append]

theorem ClosedExecution.prefix {base stop : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Observation} (run : ClosedExecution base stop safe s events t)
    (writes : List (Address × BitVec 8)) (allowed : ∀ w ∈ writes, safe w.1) :
    ClosedExecution base stop safe (applyPeerWrites s writes) events (applyPeerWrites t writes) := by
  induction run with
  | done s returned => exact .done _ (by simpa only [applyPeerWrites_regs] using returned)
  | next step rest ih =>
    apply ClosedExecution.next ?_ ih
    intro later permitted
    have both : ∀ w ∈ writes ++ later, safe w.1 := by
      intro w member
      simp only [List.mem_append] at member
      exact member.elim (allowed w) (permitted w)
    simpa only [applyPeerWrites_append] using step (writes ++ later) both

theorem Interleaves.peers_before {base stop : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Observation} (writes : List (Address × BitVec 8))
    (allowed : ∀ w ∈ writes, safe w.1)
    (run : Interleaves base stop safe (applyPeerWrites s writes) events t) : Interleaves base stop safe s events t := by
  induction writes generalizing s with
  | nil => exact run
  | cons w rest ih =>
    apply Interleaves.peer w.1 w.2 (allowed w (by simp))
    apply ih (by intro v member; exact allowed v (by simp [member]))
    exact run

/-- Given proved closed locality, all finite slots of peer stores have the serial result. -/
theorem ClosedExecution.schedule {base stop : Address} {safe : Address → Prop} {s t : Machine}
    {events : List Observation} (run : ClosedExecution base stop safe s events t)
    (slots : List (List (Address × BitVec 8))) (size : slots.length = events.length + 1)
    (allowed : ∀ w ∈ slots.flatten, safe w.1) :
    Interleaves base stop safe s events (applyPeerWrites t slots.flatten) := by
  induction events generalizing s t slots with
  | nil =>
    cases run with
    | done state returned =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have nil : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
        apply Interleaves.peers_before first
        · intro w member; apply allowed w; simp [member]
        · exact .done _ (by simpa only [applyPeerWrites_regs] using returned)
  | cons event events ih =>
    cases run with
    | next step rest =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length + 1 := by simpa using size
        have firstAllowed : ∀ w ∈ first, safe w.1 := by intro w member; apply allowed w; simp [member]
        have laterAllowed : ∀ w ∈ later.flatten, safe w.1 := by intro w member; apply allowed w; simp [member]
        have prefixed := rest.prefix first firstAllowed
        have scheduled := ih prefixed later laterSize laterAllowed
        have one := Interleaves.cpu (step first firstAllowed) scheduled
        have all := Interleaves.peers_before first firstAllowed one
        simpa only [List.flatten_cons, applyPeerWrites_append] using all

theorem ClosedExecution.serial {base stop : Address} {safe : Address → Prop}
    {s t : Machine} {events : List Observation} (run : ClosedExecution base stop safe s events t) :
    FirstReturn base stop s events t := by
  induction run with
  | done s returned => exact .done s returned
  | next step rest ih =>
    obtain ⟨site, member, before, pc, fetch, decode, retire, eventEq⟩ :=
      (step [] (by simp)).site
    rw [eventEq]
    exact .next site before member pc fetch decode retire ih

end Libp2p.StreamIsProposal.RISCV64
