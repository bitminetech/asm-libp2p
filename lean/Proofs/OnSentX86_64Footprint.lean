import Proofs.OnSentX86_64Control

namespace Libp2p.OnSent.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)
open VarintLength.X86_64 (ambient)

set_option maxRecDepth 12000
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

variable {base : Val} {s t v : Cpu} {extent : Nat} {g : Conn.Geometry}

theorem outside (base : Val) (s : Cpu) (g : Conn.Geometry) (a : Val)
    (frameFree : ¬ Span (extentStack s) 128 a) (unmodified : ¬ Modified s g a) :
    (finalMemory base s g).read a = s.mem.read a := by
  have inA : Span a 1 a := ⟨0, by decide, (BitVec.add_zero _).symm⟩
  have atA {x : Val} (h : Span a 1 x) : x = a := by
    obtain ⟨i, hi, hx⟩ := h
    have z : i = 0 := by omega
    subst i
    exact hx.trans (BitVec.add_zero _)
  have dis (off : Nat) (fits : off + 8 ≤ 128) :
      Disjoint a 1 (extentStack s + BitVec.ofNat 64 off) 8 :=
    fun _ h m => frameFree (atA h ▸ subspan fits m)
  have d32 : Disjoint a 1 (stackWord s 32) 8 := by rw [word_address]; exact dis 104 (by decide)
  have d40 : Disjoint a 1 (stackWord s 40) 8 := by rw [word_address]; exact dis 112 (by decide)
  have push : Disjoint a 1 (stack s) 8 := by rw [← stack_frame]; exact dis 64 (by decide)
  have stage : Agree (spills base s) s.mem a 1 :=
    Agree.writeWord (Agree.writeWord (Agree.writeWord (fun _ _ => rfl) d32) d40) push
  have nested : Agree (Conn.X86_64.returnMemory (conn base) (calleeEntryState base s) g) s.mem a 1 := by
    intro x hx
    refine Eq.trans (Conn.X86_64.outside ?_ ?_) (stage x hx)
    · rw [lookupStack]
      rintro ⟨i, hi, eq⟩
      exact frameFree ⟨i, by omega, (atA hx).symm.trans eq⟩
    · change ¬ Span (stackWord s 48) 8 x
      rw [word_address]
      exact dis 120 (by decide) x hx
  unfold finalMemory
  split
  · exact nested a inA
  · rename_i update h
    exact Agree.writeWord nested (fun x hx hit => unmodified ⟨update, h, atA hx ▸ hit⟩) a inA

theorem nestedFootprint (e : Entry base s extent g) {event : Event}
    (member : event ∈ Conn.X86_64.trace (conn base) (calleeEntryState base s) g)
    {w a n} (hit : (w, a, n) ∈ event.2) : AuthorizedAccess s extent g w a n := by
  obtain ⟨width, ok⟩ := Conn.X86_64.footprint (checked_entry e) member hit
  refine ⟨width, ?_⟩
  cases w <;> simp only [Bool.false_eq_true, if_false, if_true, lookupStack] at *
  · rcases ok with arg | stack | state
    · exact .inr (.inl arg)
    · exact .inl (narrowStack s stack)
    · exact .inr (.inr (.inr state))
  · left
    rcases ok with out | stack
    · exact ⟨120, by decide, out.trans (word_address s 48)⟩
    · obtain ⟨i, hi, eq⟩ := stack
      exact ⟨i, by omega, eq⟩

theorem footprint (e : Entry base s extent g) {event : Event}
    (member : event ∈ fullTrace base s g) {w a n} (hit : (w, a, n) ∈ event.2) :
    AuthorizedAccess s extent g w a n := by
  simp only [fullTrace, List.mem_append] at member
  rcases member with (start | nested) | tail
  · obtain ⟨i, small, rfl⟩ := List.mem_map.mp start
    have bound := List.mem_range.mp small
    have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
    all_goals rcases hit with ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl, .inl ⟨104, by decide, word_address s 32⟩⟩
    · exact ⟨rfl, .inl ⟨112, by decide, word_address s 40⟩⟩
    · exact ⟨rfl, .inl ⟨64, by decide, (stack_frame s).symm⟩⟩
  · exact nestedFootprint e nested hit
  · simp only [returnTrace, List.mem_append] at tail
    rcases tail with (resume | body) | finish
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at resume
      rcases resume with rfl | rfl | rfl <;> simp at hit
      rcases hit with ⟨rfl,rfl,rfl⟩
      exact ⟨rfl, .inl ⟨120, by decide, word_address s 48⟩⟩
    · cases change : reference (request s g) (wordsAt s) with
      | none =>
        rw [change] at body
        simp only [List.mem_singleton] at body
        subst event
        contradiction
      | some update =>
        obtain ⟨_, _, _, al, fits⟩ := update_slot change e.valid
        rw [change] at body
        simp only [List.mem_cons, List.not_mem_nil, or_false] at body
        rcases body with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
        all_goals rcases hit with ⟨rfl,rfl,rfl⟩
        · exact ⟨rfl, .inl ⟨104, by decide, word_address s 32⟩⟩
        · exact ⟨rfl, .inl ⟨112, by decide, word_address s 40⟩⟩
        · exact ⟨rfl, .inr (.inr (.inr ⟨_, fits, al, rfl⟩))⟩
        · exact ⟨rfl, .inr (.inr (.inl rfl))⟩
        · exact ⟨rfl, .inr ⟨update, change, fits, al, rfl⟩⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at finish
      rcases finish with rfl | rfl <;> simp at hit
      rcases hit with ⟨rfl,rfl,rfl⟩
      exact ⟨rfl, .inl ⟨128, by decide, stack_initial s⟩⟩

end Libp2p.OnSent.X86_64
