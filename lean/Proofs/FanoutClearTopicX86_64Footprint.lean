import Proofs.FanoutClearTopicX86_64Outcome
import Requirements.FanoutClearTopicX86_64Equal

namespace Libp2p.FanoutClearTopic.X86_64

open X86
open MplexHeader (Span subspan)

set_option maxHeartbeats 1500000

theorem dataProtected {base : Val} {s : Cpu} (e : Entry base s) {n : Nat} {a : Val}
    {w : Bool} (h : DataAt s n a w) : Protected base s a := by
  rcases h with stk | ⟨_, state | query⟩ | ⟨bound, flags | count⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl stk)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl state))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr query))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (subspan (flagsFits e.geometry bound) flags)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (subspan (countFits e.geometry) count)))))

private theorem slotData {s : Cpu} {n i : Nat} (fit : i < 9) {p : Val} {w : Bool}
    (has : Span (slot s i) 8 p) : DataAt s n p w :=
  Or.inl (slotFrame s fit has)

private theorem headerData {base : Val} {s : Cpu} (e : Entry base s) (n field : Nat)
    (fit : field + 8 ≤ 2008) {p : Val} (has : Span (address (input s).state field) 8 p) :
    DataAt s n p false :=
  Or.inr (Or.inl ⟨rfl, Or.inl (subspan (Nat.le_trans fit (stateHeaderFits e.geometry)) has)⟩)

private theorem queryData (s : Cpu) (n field : Nat) (fit : field + 8 ≤ 16)
    {p : Val} (has : Span (address (input s).query field) 8 p) : DataAt s n p false :=
  Or.inr (Or.inl ⟨rfl, Or.inr (subspan fit has)⟩)

private theorem siteData {base : Val} {s : Cpu} (e : Entry base s) {i n : Nat}
    (iterationOnly : i = 20 ∨ i = 24 ∨ i = 25 ∨ i = 27 → n < (input s).peers)
    {a : Val} {len : Nat} {w : Bool} (seen : (w,a,len) ∈ (access base s n i).2)
    {p : Val} (has : Span a len p) : DataAt s n p w := by
  unfold access accessData at seen
  split at seen <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
  all_goals rcases seen with ⟨rfl,rfl,rfl⟩
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact queryData s n 0 (by decide) (by simpa [address] using has)
  · exact queryData s n 8 (by decide) has
  · exact headerData e n peerCountField (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact Or.inr (Or.inr ⟨iterationOnly (by simp), Or.inl has⟩)
  · exact Or.inr (Or.inr ⟨iterationOnly (by simp), Or.inl has⟩)
  · exact Or.inr (Or.inr ⟨iterationOnly (by simp), Or.inr has⟩)
  · exact Or.inr (Or.inr ⟨iterationOnly (by simp), Or.inr has⟩)
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has

private theorem leafData {base : Val} {s : Cpu} (e : Entry base s) (n i : Nat)
    {a : Val} {len : Nat} {w : Bool}
    (seen : (w,a,len) ∈
      (PeerTopicAt.X86_64.eventAt (leaf base) (slot s 1) (input s).state (slot s 3) (slot s 0) i).2)
    {p : Val} (has : Span a len p) : DataAt s n p w := by
  unfold PeerTopicAt.X86_64.eventAt at seen
  split at seen <;> simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
  all_goals rcases seen with ⟨rfl,rfl,rfl⟩
  · exact headerData e n PeerTopicAt.topicCountField (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) ((slotNext s 1) ▸ has)
  · exact headerData e n PeerTopicAt.peerTopicOffsetField (by decide) has
  · exact slotData (by decide) has
  · exact slotData (by decide) has

theorem traceData {base : Val} {s : Cpu} (e : Entry base s)
    {event : Event} (seen : event ∈ fullTrace base s)
    {a : Val} {len : Nat} {w : Bool} (used : (w,a,len) ∈ event.2)
    {p : Val} (has : Span a len p) : ∃ n, DataAt s n p w := by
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

private theorem siteFits (i : Nat) (bound : i < 37) : offsets[i]! < 123 := by
  have h : ∀ j : Fin 37, offsets[j.val]! < 123 := by decide +kernel
  exact h ⟨i,bound⟩

theorem traceCode {base : Val} {s : Cpu} {event : Event} (seen : event ∈ fullTrace base s) :
    Span base 123 event.1 ∨ Span (leaf base) 32 event.1 := by
  have wrap (n i : Nat) (bound : i < 37) : Span base 123 (access base s n i).1 :=
    ⟨offsets[i]!,siteFits i bound,rfl⟩
  simp only [fullTrace, List.mem_append, List.mem_flatMap] at seen
  rcases seen with (init | ⟨n, _, loop⟩) | done
  · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp init
    exact Or.inl (wrap 0 i (by have := List.mem_range.mp inside; omega))
  · simp only [iteration, List.mem_append] at loop
    rcases loop with (((before | nested) | after) | marked) | next
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp before
      exact Or.inl (wrap n _ (by have := List.mem_range.mp inside; omega))
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp nested
      have bound : i < 8 := by simp [PeerTopicAt.X86_64.path] at inside; omega
      have fit : ∀ j : Fin 8, PeerTopicAt.X86_64.offsets[j.val]! < 32 := by decide +kernel
      exact Or.inr ⟨_,fit ⟨i,bound⟩,rfl⟩
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp after
      exact Or.inl (wrap n _ (by simp at inside; omega))
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp marked
      exact Or.inl (wrap n _ (by split at inside <;> simp_all <;> omega))
    · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp next
      exact Or.inl (wrap n _ (by simp at inside; omega))
  · obtain ⟨i, inside, rfl⟩ := List.mem_map.mp done
    exact Or.inl (wrap 0 _ (by simp at inside; omega))

end Libp2p.FanoutClearTopic.X86_64
