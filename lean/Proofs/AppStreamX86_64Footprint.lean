import Proofs.AppStreamX86_64Finish

namespace Libp2p.AppStream.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree readWord_disjoint)

variable [placement : Placement] [inner : Stream.X86_64.Placement]

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

theorem outside {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) (a : Val) (frameFree : ¬ Span (wholeFrame s) 128 a)
    (outputFree : ¬ Span s.regs.rdx 8 a) :
    (finalMemory base s g).read a = s.mem.read a := by
  have inA : Span a 1 a := ⟨0, by decide, (BitVec.add_zero _).symm⟩
  have atA {x : Val} (h : Span a 1 x) : x = a := by
    obtain ⟨i, hi, hx⟩ := h
    have z : i = 0 := by omega
    subst i
    exact hx.trans (BitVec.add_zero _)
  have dis (off : Nat) (fits : off + 8 ≤ 128) :
      Disjoint a 1 (wholeFrame s + BitVec.ofNat 64 off) 8 :=
    fun _ h m => frameFree (atA h ▸ subspan fits m)
  have out : Disjoint a 1 s.regs.rdx 8 := fun _ h m => outputFree (atA h ▸ m)
  have d32 : Disjoint a 1 (frame s + 32) 8 := by rw [(spillLocations s).1]; exact dis 104 (by decide)
  have d40 : Disjoint a 1 (frame s + 40) 8 := by rw [(spillLocations s).2.1]; exact dis 112 (by decide)
  have push : Disjoint a 1 (pushed s) 8 := by rw [push_offset]; exact dis 64 (by decide)
  have stage : Agree (staged base s 5).mem s.mem a 1 :=
    Agree.writeWord (Agree.writeWord (Agree.writeWord (fun _ _ => rfl) d32) d40) push
  have nested : Agree (Stream.X86_64.returnMemory (leaf base) (invoke s) g) s.mem a 1 := by
    rw [invoke_staged e]
    intro x hx
    refine Eq.trans (Stream.X86_64.outside ?_ ?_) (stage x hx)
    · rw [nested_stack]
      rintro ⟨i, hi, eq⟩
      exact frameFree ⟨i, by omega, (atA hx).symm.trans eq⟩
    · change ¬ Span (resultSlot s) 8 x
      rw [resultAddress]
      exact dis 120 (by decide) x hx
  exact Agree.writeWord nested out (word := result s g) a inA

theorem nestedFootprint {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {event : Access}
    (member : event ∈ Stream.X86_64.trace (leaf base) (invoke s) g)
    {w a n} (hit : (w, a, n) ∈ event.2) : AuthorizedAccess s extent w a n := by
  obtain ⟨width, ok⟩ := Stream.X86_64.footprint (nested_entry e) member hit
  refine ⟨width, ?_⟩
  rw [invoke_staged e, nested_stack] at ok
  cases w
  · rcases ok with arg | frame | word
    · exact .inl arg
    · obtain ⟨i, hi, eq⟩ := frame
      exact .inr (.inl ⟨i, by omega, eq⟩)
    · exact .inr (.inr word)
  · right
    rcases ok with out | stack
    · exact ⟨120, by decide, out.trans (resultAddress s)⟩
    · obtain ⟨i, hi, eq⟩ := stack
      exact ⟨i, by omega, eq⟩

theorem footprint {base : Val} {s : Cpu} {extent : Nat} {g : Geometry}
    (e : Entry base s extent g) {event : Access}
    (member : event ∈ trace base s g) {w a n} (hit : (w, a, n) ∈ event.2) :
    AuthorizedAccess s extent w a n := by
  simp only [trace, List.mem_append] at member
  rcases member with start | nested | tail
  · simp only [prefixTrace, List.mem_cons, List.not_mem_nil, or_false] at start
    rcases start with rfl | rfl | rfl | rfl | rfl
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
    all_goals rcases hit with ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl, .inr ⟨104, by decide, (spillLocations s).1⟩⟩
    · exact ⟨rfl, .inr ⟨112, by decide, (spillLocations s).2.1⟩⟩
    · exact ⟨rfl, .inr ⟨64, by decide, push_offset s⟩⟩
  · exact nestedFootprint e nested hit
  · obtain ⟨i, path, rfl⟩ := List.mem_map.mp tail
    have field (f : Nat) (aligned : f % 8 = 0) (fits : f + 8 ≤ Stream.stride)
        (atField : i = 10 ∨ i = 12) :
        AuthorizedAccess s extent false (s.regs.rdi + BitVec.ofNat 64 (live s g + f)) 8 := by
      have present : live s g ≠ 0 := by
        intro absent
        simp [suffixPath, absent] at path
        omega
      obtain ⟨al, bound⟩ := liveOffset_geometry e.valid (wordAt s) (handle s) present
      change live s g % 8 = 0 at al
      change live s g + Stream.stride ≤ extent at bound
      exact ⟨rfl, .inr (.inr ⟨live s g + f, by omega, by rw [Nat.add_mod, al, aligned], rfl⟩)⟩
    change (w, a, n) ∈ (match i with
      | 5 => [(false, frame s + 32, 8)]
      | 6 => [(false, frame s + 40, 8)]
      | 7 => [(false, resultSlot s, 8)]
      | 10 => [(false, s.regs.rdi + BitVec.ofNat 64 (live s g + kindField), 8)]
      | 12 => [(false, s.regs.rdi + BitVec.ofNat 64 (live s g + flagsField), 8)]
      | 15 => [(true, s.regs.rdx, 8)]
      | 18 => [(false, s.regs.rsp, 8)]
      | _ => []) at hit
    split at hit
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hit
    all_goals rcases hit with ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl, .inr (.inl ⟨104, by decide, (spillLocations s).1⟩)⟩
    · exact ⟨rfl, .inr (.inl ⟨112, by decide, (spillLocations s).2.1⟩)⟩
    · exact ⟨rfl, .inr (.inl ⟨120, by decide, resultAddress s⟩)⟩
    · exact field kindField (by decide) (by decide) (by omega)
    · exact field flagsField (by decide) (by decide) (by omega)
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr (.inl ⟨128, by decide, (spillLocations s).2.2⟩)⟩

end Libp2p.AppStream.X86_64
