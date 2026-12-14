import Proofs.OutDropRISCV64Finish

noncomputable section

namespace Libp2p.OutDrop.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine)
open VarintLength.RISCV64 (region_contains_offset patchWord applyPeerWrites)
open MplexHeader.RISCV64 (physicalApart)

set_option maxRecDepth 50000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

variable {c : Call} {p : Placement} {s t u : Machine} {i j : Fin 30}

theorem traced (e : Entry c p s) :
    ∃ t events, ClosedPath c p events s t ∧ Trace c events ∧ ABI c p s t ∧ Result c p s t ∧
      Unchanged c p s t := by
  by_cases valid : accepts c.length c.count
  · obtain ⟨a, first, h⟩ := ready e valid
    obtain ⟨b, events, mid, fetch, data, resumed⟩ := invoke e valid h
    obtain ⟨v, last, abi, result, outside⟩ := finish e valid resumed
    refine ⟨v, _, (first.concat mid).concat last, ?_, abi, result, outside⟩
    unfold Trace
    simp only [List.map_append, List.flatMap_append, fetch, data, List.append_assoc]
    exact ⟨rfl, trivial⟩
  · obtain ⟨v, path', abi, result, mem⟩ := reject e valid
    refine ⟨v, c.prefix, path', ?_, abi, result, fun a _ => by rw [mem]⟩
    unfold accepts at valid
    simp [Trace, Call.middle, Call.middleAccess, Call.suffix, valid]

theorem Trace.length {events : List Event} (trace : Trace c events) :
    events.length = c.prefix.length + c.middle.length + c.suffix.length := by
  simpa [Nat.add_assoc] using congrArg List.length trace.1

theorem bound (c : Call) :
    c.prefix.length + c.middle.length + c.suffix.length ≤ 59 + 7 * (c.length - c.count) := by
  by_cases valid : accepts c.length c.count
  · have small := Nat.not_lt_of_ge valid.1
    have fit := Nat.not_lt_of_ge valid.2
    have len := Copy.RISCV64.callTrace_length c.copyJob (c.slot 6) c.payload
    change _ ≤ 31 + 7 * c.amount.toNat at len
    rw [amountNat valid] at len
    simp [Call.prefix, Call.middle, Call.suffix, fit, small, valid.1, valid.2]
    omega
  · unfold accepts at valid
    simp only [Call.prefix, Call.middle, Call.suffix, if_neg valid, List.length_map]
    split
    · simp <;> omega
    · split <;> simp <;> omega

theorem sequenceEq (result : Result c p s t) (valid : accepts c.length c.count) :
    sequence (bytes c p t) (remaining c.length c.count) = (sequence (bytes c p s) c.length).drop c.count := by
  rw [← exact_suffix (bytes c p s) valid]
  apply List.map_congr_left
  intro i hi
  apply result.2.2
  have bound := valid.2
  unfold accepts at valid
  simp only [List.mem_range, remaining, if_pos valid] at hi
  omega

theorem appendWrites (s : Machine) (a b : List Peer) :
    applyPeerWrites s (a ++ b) = applyPeerWrites (applyPeerWrites s a) b := by
  simp [applyPeerWrites, List.foldl_append]


theorem ClosedPath.serial {c : Call} {p : Placement} {a b : Machine} {events : List Event}
    (run : ClosedPath c p events a b) : Retires c events a b := by
  induction run with
  | done s => exact .done s
  | next edge _ ih => exact .next (edge [] (by simp)) ih

theorem ClosedPath.peers {c : Call} {p : Placement} {a b : Machine} {events : List Event}
    (run : ClosedPath c p events a b) (writes : List Peer)
    (allowed : ∀ w ∈ writes, PeerSafe c p w.1) :
    ClosedPath c p events (applyPeerWrites a writes) (applyPeerWrites b writes) := by
  induction run with
  | done s => exact .done _
  | next edge _ ih =>
    refine .next (fun later permits => ?_) ih
    have combined : ∀ w ∈ writes ++ later, PeerSafe c p w.1 := by
      intro w member
      exact (List.mem_append.mp member).elim (allowed w) (permits w)
    simpa only [appendWrites] using edge (writes ++ later) combined

theorem ClosedPath.schedule {c : Call} {p : Placement} {a b : Machine} {events : List Event}
    (run : ClosedPath c p events a b) (slots : List (List Peer))
    (size : slots.length = events.length + 1) (allowed : ∀ w ∈ slots.flatten, PeerSafe c p w.1) :
    Interleaves c events slots a (applyPeerWrites b slots.flatten) := by
  induction events generalizing a b slots with
  | nil =>
    cases run with
    | done s =>
      cases slots with
      | nil => simp at size
      | cons first rest =>
        have tailNil : rest = [] := by cases rest <;> simp_all
        subst rest
        simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at allowed ⊢
        exact .done _ first
  | cons event events ih =>
    cases run with
    | next edge tail =>
      cases slots with
      | nil => simp at size
      | cons first later =>
        have laterSize : later.length = events.length + 1 := by simpa using size
        have firstAllowed : ∀ w ∈ first, PeerSafe c p w.1 := by
          intro w member
          exact allowed w (by simp [member])
        have laterAllowed : ∀ w ∈ later.flatten, PeerSafe c p w.1 := by
          intro w member
          exact allowed w (by simp [member])
        have rest := ih (tail.peers first firstAllowed) later laterSize laterAllowed
        simp only [List.flatten_cons, appendWrites]
        exact .next (edge first firstAllowed) rest


end Libp2p.OutDrop.RISCV64
