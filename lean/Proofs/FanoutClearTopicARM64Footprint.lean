import Proofs.FanoutClearTopicARM64Outcome
import Requirements.FanoutClearTopicARM64Equal

namespace Libp2p.FanoutClearTopic.ARM64

open Arm64
open MplexHeader (Span subspan)

set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

theorem dataProtected {base : Addr} {s : State} (e : Entry base s) {n : Nat} {a : Addr}
    {w : Bool} (h : DataAt s n a w) : Protected base s a := by
  rcases h with stk | ⟨_, state | query⟩ | ⟨bound, flags | count⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl stk)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl state))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr query))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (subspan (flagsFits e.geometry bound) flags)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (subspan (countFits e.geometry) count)))))

private theorem slotData (s : State) (n i : Nat) (fit : i < 9) (p : Addr) (w : Bool)
    (has : Span (slot s i) 8 p) : DataAt s n p w :=
  Or.inl (slotInside fit has)

private theorem headerData {base : Addr} {s : State} (e : Entry base s) (n field : Nat)
    (fit : field + 8 ≤ 2008) {p : Addr} (has : Span (address (input s).state field) 8 p) :
    DataAt s n p false :=
  Or.inr (Or.inl ⟨rfl, Or.inl (subspan (Nat.le_trans fit (stateHeaderFits e.geometry)) has)⟩)

private theorem queryData (s : State) (n field : Nat) (fit : field + 8 ≤ 16)
    {p : Addr} (has : Span (address (input s).query field) 8 p) : DataAt s n p false :=
  Or.inr (Or.inl ⟨rfl, Or.inr (subspan fit has)⟩)

private theorem queryBaseData (s : State) (n : Nat) {p : Addr}
    (has : Span (input s).query 8 p) : DataAt s n p false :=
  Or.inr (Or.inl ⟨rfl, Or.inr ((show Span (input s).query 16 p from by
    obtain ⟨i, fit, addr⟩ := has
    exact ⟨i, by omega, addr⟩))⟩)

private theorem flagsData {s : State} {n : Nat} (fit : n < (input s).peers) {p : Addr} {w : Bool}
    (has : Span ((input s).flagsAddress n) 8 p) : DataAt s n p w :=
  Or.inr (Or.inr ⟨fit, Or.inl has⟩)

private theorem countData {s : State} {n : Nat} (fit : n < (input s).peers) {p : Addr} {w : Bool}
    (has : Span (input s).countAddress 8 p) : DataAt s n p w :=
  Or.inr (Or.inr ⟨fit, Or.inr has⟩)

private theorem siteData {base : Addr} {s : State} (e : Entry base s) {i n : Nat}
    (iterationOnly : i = 18 ∨ i = 22 ∨ i = 23 ∨ i = 25 → n < (input s).peers)
    {a : Addr} {len : Nat} {w : Bool} (seen : (a,len,w) ∈ (access base s n i).2)
    {p : Addr} (has : Span a len p) : DataAt s n p w := by
  unfold access at seen
  split at seen <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
  · rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact slotData s n 0 (by decide) p _ has
    · exact slotData s n 1 (by decide) p _ has
  · rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact slotData s n 2 (by decide) p _ has
    · exact slotData s n 3 (by decide) p _ has
  · rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact slotData s n 4 (by decide) p _ has
    · exact slotData s n 5 (by decide) p _ has
  · rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact queryBaseData s n has
    · exact queryData s n 8 (by decide) has
  · rcases seen with ⟨rfl,rfl,rfl⟩
    exact headerData e n peerCountField (by decide) has
  · rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact slotData s n 6 (by decide) p _ has
    · exact slotData s n 7 (by decide) p _ has
  · rcases seen with ⟨rfl,rfl,rfl⟩
    exact slotData s n 8 (by decide) p _ has
  · rcases seen with ⟨rfl,rfl,rfl⟩
    exact flagsData (iterationOnly (Or.inl rfl)) has
  · rcases seen with ⟨rfl,rfl,rfl⟩
    exact flagsData (iterationOnly (Or.inr (Or.inl rfl))) has
  · rcases seen with ⟨rfl,rfl,rfl⟩
    exact countData (iterationOnly (Or.inr (Or.inr (Or.inl rfl)))) has
  · rcases seen with ⟨rfl,rfl,rfl⟩
    exact countData (iterationOnly (Or.inr (Or.inr (Or.inr rfl)))) has
  · rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact slotData s n 4 (by decide) p _ has
    · exact slotData s n 5 (by decide) p _ has
  · rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact slotData s n 2 (by decide) p _ has
    · exact slotData s n 3 (by decide) p _ has
  · rcases seen with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact slotData s n 0 (by decide) p _ has
    · exact slotData s n 1 (by decide) p _ has

private theorem leafSite (base : Addr) (s : State) (i : Nat) :
    (leafAccess (leaf base)
      (PeerTopicAt.ARM64.eventAt (leaf base) (slot s 6) (input s).state (slot s 8) i)).1 =
      address (leaf base) (4*i) := rfl

private theorem leafData {base : Addr} {s : State} (e : Entry base s) (n i : Nat)
    {a : Addr} {len : Nat} {w : Bool}
    (seen : (a,len,w) ∈ (leafAccess (leaf base)
      (PeerTopicAt.ARM64.eventAt (leaf base) (slot s 6) (input s).state (slot s 8) i)).2)
    {p : Addr} (has : Span a len p) : DataAt s n p w := by
  have reads (j : Nat) (h : j = 0 ∨ j = 4) :
      ((leaf base + BitVec.ofNat 64 (4*j)) == leaf base + 24) = false := by
    rcases h with rfl | rfl
    · change ((leaf base + 0#64) == leaf base + 24#64) = false
      generalize leaf base = target
      bv_decide
    · change ((leaf base + 16#64) == leaf base + 24#64) = false
      generalize leaf base = target
      bv_decide
  unfold leafAccess PeerTopicAt.ARM64.eventAt at seen
  split at seen
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq, reads 0 (Or.inl rfl)] at seen
    rcases seen with ⟨rfl,rfl,rfl⟩
    exact headerData e n PeerTopicAt.topicCountField (by decide) has
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at seen
    rcases seen with ⟨rfl,rfl,_⟩
    exact slotData s n 6 (by decide) p _ has
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at seen
    rcases seen with ⟨rfl,rfl,_⟩
    have next : slot s 6 + 8 = slot s 7 := by
      unfold slot address
      rw [BitVec.add_assoc]
      rfl
    exact slotData s n 7 (by decide) p _ (next ▸ has)
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq, reads 4 (Or.inr rfl)] at seen
    rcases seen with ⟨rfl,rfl,rfl⟩
    exact headerData e n PeerTopicAt.peerTopicOffsetField (by decide) has
  · simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at seen
    rcases seen with ⟨rfl,rfl,_⟩
    exact slotData s n 8 (by decide) p _ has
  · simp at seen

theorem eventBounds {base : Addr} {s : State}
    {event : Access} (seen : event ∈ fullTrace base s) :
    (∃ i < 33, event.1 = site base i) ∨ (∃ i < 9, event.1 = address (leaf base) (4*i)) := by
  have wrap : ∀ n i, i < 33 →
      (∃ j < 33, (access base s n i).1 = site base j) ∨
      (∃ j < 9, (access base s n i).1 = address (leaf base) (4*j)) :=
    fun _ i h => Or.inl ⟨i,h,rfl⟩
  simp only [fullTrace, List.mem_append, List.mem_flatMap] at seen
  rcases seen with (init | ⟨n, _, loop⟩) | done
  · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp init
    exact wrap _ _ (by have := List.mem_range.mp inside; omega)
  · simp only [iteration, List.mem_append] at loop
    rcases loop with (((before | nested) | after) | marked) | next
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp before
      exact wrap _ _ (by simp at inside; omega)
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp nested
      exact Or.inr ⟨i, by simp [PeerTopicAt.ARM64.path] at inside; omega, leafSite base s i⟩
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp after
      exact wrap _ _ (by simp at inside; omega)
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp marked
      exact wrap _ _ (by split at inside <;> simp_all <;> omega)
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp next
      exact wrap _ _ (by simp at inside; omega)
  · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp done
    exact wrap _ _ (by simp at inside; omega)

theorem traceData {base : Addr} {s : State} (e : Entry base s)
    {event : Access} (seen : event ∈ fullTrace base s)
    {a : Addr} {len : Nat} {w : Bool} (used : (a,len,w) ∈ event.2)
    {p : Addr} (has : Span a len p) : ∃ n, DataAt s n p w := by
  simp only [fullTrace, List.mem_append, List.mem_flatMap] at seen
  rcases seen with (init | ⟨n, bound, loop⟩) | done
  · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp init
    have small := List.mem_range.mp inside
    exact ⟨0, siteData e (by intro claim; omega) used has⟩
  · have valid := List.mem_range.mp bound
    simp only [iteration, List.mem_append] at loop
    rcases loop with (((before | nested) | after) | marked) | next
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp before
      exact ⟨n, siteData e (fun _ => valid) used has⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp nested
      exact ⟨n, leafData e n i used has⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp after
      exact ⟨n, siteData e (fun _ => valid) used has⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp marked
      exact ⟨n, siteData e (fun _ => valid) used has⟩
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp next
      exact ⟨n, siteData e (fun _ => valid) used has⟩
  · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp done
    simp at inside
    exact ⟨0, siteData e (by intro claim; omega) used has⟩

theorem traceCode {base : Addr} {s : State}
    {event : Access} (seen : event ∈ fullTrace base s)
    {p : Addr} (has : Span event.1 4 p) : Span base 132 p ∨ Span (leaf base) 36 p := by
  rcases eventBounds seen with ⟨i, bound, atPc⟩ | ⟨i, bound, atPc⟩
  · rw [atPc] at has
    exact Or.inl (subspan (show 4*i + 4 ≤ 132 by omega) has)
  · rw [atPc] at has
    exact Or.inr (subspan (show 4*i + 4 ≤ 36 by omega) has)

end Libp2p.FanoutClearTopic.ARM64
