import Proofs.QResetX86_64Serial
import Proofs.QResetX86_64Schedule

namespace Libp2p.QReset.X86_64

open X86
open MplexHeader (Span subspan)
open VarintLength.X86_64 (ambient writeN_outside)
variable [placement : Placement]

set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

private theorem stackByte (s : Cpu) {off : Nat} (h : off + 8 ≤ 88) (i : Fin 8) :
    Span (stack s) 88 (slot s off + BitVec.ofNat 64 i.val) :=
  ⟨off + i.val, by have := i.isLt; omega, (slot_add s off i.val)⟩

private theorem queueByte (s : Cpu) (q : Input) {off : Nat} (h : off + 8 ≤ q.header.size.toNat) (i : Fin 8) :
    Span s.regs.rdi q.header.size.toNat (queue s off + BitVec.ofNat 64 i.val) :=
  ⟨off + i.val, by have := i.isLt; omega, by simp [queue, BitVec.ofNat_add, BitVec.add_assoc]⟩

private theorem fitsByte (s : Cpu) (q : Input) (fits : q.fits) {off : Nat} (h : off + 8 ≤ 32) (i : Fin 8) :
    QueueWrites s q (queue s ((reservation q).offset + off) + BitVec.ofNat 64 i.val) :=
  ⟨fits, .inr ⟨off + i.val, by have := i.isLt; omega,
    by simp [queue, BitVec.ofNat_add, BitVec.add_assoc, Nat.add_assoc]⟩⟩

private theorem countByte (s : Cpu) (q : Input) (fits : q.fits) (i : Fin 8) :
    QueueWrites s q (queue s 16 + BitVec.ofNat 64 i.val) := ⟨fits, .inl ⟨i.val, i.isLt, rfl⟩⟩

private theorem authorized_stack (s : Cpu) (q : Input) (w : Bool) {off : Nat}
    (h : off + 8 ≤ 88) (i : Fin 8) :
    Authorized s q (slot s off + BitVec.ofNat 64 i.val) w := .inl (stackByte s h i)

theorem trace_access {base : Val} {s : Cpu} {q : Input} (e : Entry base s q)
    {ev : Event} (member : ev ∈ fullTrace base s q) (w : Bool) (p : Val) (n : Nat)
    (access : (w,p,n) ∈ ev.2) (i : Fin n) :
    Authorized s q (p + BitVec.ofNat 64 i.val) w := by
  simp only [fullTrace, List.mem_append] at member
  rcases member with (setup | nested) | tail
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp setup
    simp only [setupTrace] at access
    split at access
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    all_goals obtain ⟨rfl, rfl, rfl⟩ := access
    · exact .inr (.inl ⟨i.val, i.isLt, rfl⟩)
    all_goals exact authorized_stack s q _ (by decide) i
  · obtain ⟨k, h, rfl⟩ := List.mem_map.mp nested
    have header : 24 ≤ q.header.size.toNat := by have h := e.layout.2.1; change 24 + _ ≤ _ at h; omega
    have success : (k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15) → q.fits := by
      intro edge
      by_cases fits : q.fits
      · exact fits
      have full := fits
      have he : ¬ (reservation q).enough := fun h => full ((reservation_fits _ e.layout).mp h)
      simp [QEvent.X86_64.path, he, List.mem_append] at h
      omega
    simp only [leafTrace] at access
    split at access
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
    all_goals obtain ⟨rfl, rfl, rfl⟩ := access
    · exact authorized_stack s q _ (by decide) i
    · exact authorized_stack s q _ (by decide) i
    · exact .inr (.inr (queueByte s q (by omega) i))
    · exact .inr (.inr (queueByte s q (by omega) i))
    · exact .inr (countByte s q (success (by simp_all)) i)
    · rw [reservation_last]
      exact .inr (fitsByte s q (success (by simp_all)) (off := 24) (by decide) i)
    · exact .inr (fitsByte s q (success (by simp_all)) (off := 0) (by decide) i)
    · exact .inr (fitsByte s q (success (by simp_all)) (off := 8) (by decide) i)
    all_goals exact authorized_stack s q _ (by decide) i
  · by_cases fit : q.fits
    · simp [returnTrace, fit] at tail
      rcases tail with h | h | h | h | h | h | h | h <;> subst ev
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
      all_goals obtain ⟨rfl, rfl, rfl⟩ := access
      · exact authorized_stack s q _ (by decide) i
      · exact authorized_stack s q _ (by decide) i
      · exact authorized_stack s q _ (by decide) i
      · exact .inr (fitsByte s q fit (off := 16) (by decide) i)
      · rw [← slot80 s]
        exact authorized_stack s q _ (by decide) i
    · simp [returnTrace, fit] at tail
      rcases tail with h | h | h | h <;> subst ev
      all_goals simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at access
      obtain ⟨rfl, rfl, rfl⟩ := access
      rw [← slot80 s]
      exact authorized_stack s q _ (by decide) i

theorem range_trace {base : Val} {s : Cpu} {q : Input} {e : Event} (h : e ∈ fullTrace base s q) :
    Span base image.length e.1 ∨ Span (leaf base) QEvent.X86_64.image.length e.1 := by
  simp only [fullTrace, List.mem_append] at h
  rcases h with (head | middle) | tail
  · obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp head
    have idx : i < 9 := List.mem_range.mp onPath
    have choices : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact .inl ⟨_, by change _ < 79; decide, rfl⟩
  · obtain ⟨i, onPath, rfl⟩ := List.mem_map.mp middle
    have idx : i < 20 := by
      by_cases enough : (reservation q).enough <;>
        simp [QEvent.X86_64.path, enough, List.mem_append, List.mem_map] at onPath <;> omega
    have bound : ∀ j : Fin 20, QEvent.X86_64.offsets[j.val]! < QEvent.X86_64.image.length := by decide +kernel
    exact .inr ⟨_, bound ⟨i, idx⟩, rfl⟩
  · by_cases fit : q.fits
    · simp [returnTrace, fit] at tail
      rcases tail with h | h | h | h | h | h | h | h <;> subst e <;> exact .inl ⟨_, by change _ < 79; decide, rfl⟩
    · simp [returnTrace, fit] at tail
      rcases tail with h | h | h | h <;> subst e <;> exact .inl ⟨_, by change _ < 79; decide, rfl⟩

theorem frame_memory (base : Val) (s : Cpu) (q : Input) (a : Val)
    (stackSafe : ¬ Span (stack s) 88 a) (queueSafe : ¬ QueueWrites s q a) :
    (finalMemory base s q).read a = s.mem.read a := by
  have stackWord (off : Nat) (within : off + 8 ≤ 88) (i : Nat) (inside : i < 8) :
      a ≠ slot s off + BitVec.ofNat 64 i := fun same =>
    stackSafe (same.symm ▸ stackByte s within ⟨i, inside⟩)
  have queueWord (fits : q.fits) (off : Nat) (within : off + 8 ≤ 32) (i : Nat) (inside : i < 8) :
      a ≠ queue s (QRoom.headerBytes + q.header.count.toNat + off) + BitVec.ofNat 64 i := fun same =>
    queueSafe (same.symm ▸ fitsByte s q fits within ⟨i, inside⟩)
  by_cases fits : q.fits
  · simp only [finalMemory, reference, if_pos fits, Mem.writeSize, Size.bytes]
    rw [writeN_outside _ _ _ _ 8 (queueWord fits 16 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 56 (by decide)),
      writeN_outside _ _ _ _ 8 (queueWord fits 8 (by decide)),
      writeN_outside _ _ _ _ 8 (by simpa using queueWord fits 0 (by decide)),
      writeN_outside _ _ _ _ 8 (queueWord fits 24 (by decide)),
      writeN_outside _ (queue s 16) _ _ 8 (fun i inside same => by
        have byte := countByte s q fits ⟨i, inside⟩
        exact queueSafe (by simpa only [same] using byte))]
    simp only [stackWrites, Mem.writeSize, Size.bytes]
    rw [writeN_outside _ _ _ _ 8 (stackWord 0 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 48 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 40 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 72 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 64 (by decide))]
  · simp only [finalMemory, reference, if_neg fits, stackWrites, Mem.writeSize, Size.bytes]
    rw [writeN_outside _ _ _ _ 8 (stackWord 0 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 48 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 40 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 72 (by decide)),
      writeN_outside _ _ _ _ 8 (stackWord 64 (by decide))]

end Libp2p.QReset.X86_64
