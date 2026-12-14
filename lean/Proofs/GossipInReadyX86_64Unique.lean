import Proofs.GossipInReadyX86_64Finish

namespace Libp2p.GossipInReady.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ambient)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3500000

private theorem separate_before (base : Addr) (left right delta : Nat)
    (apart : right ≤ delta) (fits : delta + left ≤ 2^64) :
    Disjoint base left (base - BitVec.ofNat 64 delta) right := by
  rintro a ⟨i, hi, h⟩ ⟨j, hj, k⟩
  have same := h.symm.trans k
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc] at same
  have cancel := (BitVec.add_right_inj base).mp same
  have moved := congrArg (fun a => BitVec.ofNat 64 delta + a) cancel
  dsimp only at moved
  rw [← BitVec.add_assoc, show BitVec.ofNat 64 delta + -BitVec.ofNat 64 delta = 0#64 by rw [← BitVec.sub_eq_add_neg, BitVec.sub_self], BitVec.zero_add] at moved
  have n := congrArg BitVec.toNat moved
  have di : delta + i < 2^64 := by omega
  have dj : j < 2^64 := by omega
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt di, Nat.mod_eq_of_lt dj] at n
  omega

private theorem wrapper_peer (base : Addr) :
    Disjoint base image.length (peerEntry base) PeerAt.X86_64.image.length :=
  separate_before base _ _ 9776 (by decide) (by decide)

private theorem wrapper_stream (base : Addr) :
    Disjoint base image.length (streamEntry base) StreamIndex.X86_64.image.length :=
  separate_before base _ _ 24208 (by decide) (by decide)

private theorem peer_stream (base : Addr) :
    Disjoint (peerEntry base) PeerAt.X86_64.image.length
      (streamEntry base) StreamIndex.X86_64.image.length := by
  have address : peerEntry base - BitVec.ofNat 64 14432 = streamEntry base := by
    unfold peerEntry streamEntry
    rw [BitVec.sub_sub]
    rfl
  rw [← address]
  exact separate_before _ _ _ 14432 (by decide) (by decide)

private theorem wrapper_in (base : Addr) (i : Fin 21) : Span base image.length (site base i.val) :=
  ⟨offsets[i.val]!, (show ∀ k : Fin 21, offsets[k.val]! < image.length by decide +kernel) i, rfl⟩

theorem Step.code {rights : Rights} {base : Addr} {s t : Cpu} {event : Event}
    (run : Step rights base s t event) :
    Span base image.length event.1 ∨
    Span (peerEntry base) PeerAt.X86_64.image.length event.1 ∨
    Span (streamEntry base) StreamIndex.X86_64.image.length event.1 := by
  cases run with
  | wrapper i _ pc _ _ _ =>
    apply Or.inl
    have observed : ∀ inst, (observation s inst).1 = s.rip := by
      intro ⟨op,len⟩
      cases op <;> try rfl
      · rename_i k _ _ _; cases k <;> rfl
      · rename_i t; cases t <;> rfl
    rw [observed, pc]
    exact wrapper_in _ i
  | peer span _ _ _ => exact .inr (.inl span)
  | stream span _ _ _ => exact .inr (.inr span)

private theorem peer_pc {base : Addr} {s t : Cpu} {e : Event}
    (run : PeerAt.X86_64.ObservedStep base s t e) : e.1 = s.rip := by
  cases run
  rfl

private theorem stream_pc {base : Addr} {s t : Cpu} {e : Event}
    (run : StreamIndex.X86_64.ObservedStep base s t e) : e.1 = s.rip := by
  cases run
  rfl

private theorem same_step {rights : Rights} {base : Addr} {s t u : Cpu} {e f : Event}
    (one : Step rights base s t e) (two : Step rights base s u f) : t = u := by
  cases one with
  | wrapper i live pc fetch _ _ =>
    cases two with
    | wrapper j _ _ fetch' _ _ => rw [Option.some.inj (fetch.symm.trans fetch')]
    | peer inside _ _ run =>
      exact False.elim (wrapper_peer base _ (pc.symm ▸ wrapper_in base i) (peer_pc run ▸ inside))
    | stream inside _ _ run =>
      exact False.elim (wrapper_stream base _ (pc.symm ▸ wrapper_in base i) (stream_pc run ▸ inside))
  | peer inside _ _ run =>
    cases two with
    | wrapper j _ pc _ _ _ =>
      exact False.elim (wrapper_peer base _ (pc.symm ▸ wrapper_in base j) (peer_pc run ▸ inside))
    | stream there _ _ other =>
      exact False.elim (peer_stream base _ (peer_pc run ▸ inside) (stream_pc other ▸ there))
    | peer _ _ _ run' =>
      cases run with
      | exec i _ fetched =>
        cases run' with
        | exec j _ fetched' => rw [Option.some.inj (fetched.symm.trans fetched')]
  | stream inside _ _ run =>
    cases two with
    | wrapper j _ pc _ _ _ =>
      exact False.elim (wrapper_stream base _ (pc.symm ▸ wrapper_in base j) (stream_pc run ▸ inside))
    | peer there _ _ other =>
      exact False.elim (peer_stream base _ (peer_pc other ▸ there) (stream_pc run ▸ inside))
    | stream _ _ _ run' =>
      cases run with
      | exec i _ fetched =>
        cases run' with
        | exec j _ fetched' => rw [Option.some.inj (fetched.symm.trans fetched')]

theorem Retires.unique {rights : Rights} {base : Addr} {s t u : Cpu} {events : List Event}
    (r : Retires rights base events s t) (q : Retires rights base events s u) : t = u := by
  induction r generalizing u with
  | done => cases q; rfl
  | next first rest ih =>
    cases q with
    | next other later =>
      have same := same_step first other
      cases same
      exact ih later

theorem Retires.code {rights : Rights} {base : Addr} {s t : Cpu} {events : List Event}
    (r : Retires rights base events s t) {e : Event} (member : e ∈ events) :
    Span base image.length e.1 ∨ Span (peerEntry base) PeerAt.X86_64.image.length e.1 ∨
      Span (streamEntry base) StreamIndex.X86_64.image.length e.1 := by
  induction r with
  | done => exact (List.not_mem_nil member).elim
  | next head _ ih =>
    rcases List.mem_cons.mp member with rfl | h
    · exact head.code
    · exact ih h

end Libp2p.GossipInReady.X86_64
