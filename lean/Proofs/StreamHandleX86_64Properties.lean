import Proofs.StreamHandleX86_64Schedule
import Requirements.StreamHandleX86_64Equal

namespace Libp2p.StreamHandle.X86_64

open X86
open MplexHeader (Span Disjoint subspan)
open MplexHeader.X86_64.Memory (Agree)
open VarintLength.X86_64 (ambient)

variable [placement : Placement]

omit placement in
private theorem wrapper_observation_pc (s : Cpu) (i : Instr) : (observation s i).1 = s.rip := by
  cases i with
  | mk op len => cases op <;> first | rfl | (rename_i target; cases target <;> rfl)

theorem Step.location {base : Val} {s t : Cpu} {e : Handle.X86_64.Event}
    (edge : Step base s t e) : Span base image.length e.1 ∨ Span (leaf base) Handle.X86_64.image.length e.1 := by
  cases edge with
  | caller h =>
    cases h with
    | exec i _ pc _ =>
      have valid : ∀ i : Fin 11, offsets[i.val]! < 54 := by decide +kernel
      exact .inl ⟨offsets[i.val]!, valid i, (wrapper_observation_pc _ _).trans pc⟩
  | callee mapped _ => exact .inr mapped

theorem Retires.location {base : Val} {s t : Cpu} {es : List Handle.X86_64.Event}
    (run : Retires base es s t) {e : Handle.X86_64.Event} (member : e ∈ es) :
    Span base image.length e.1 ∨ Span (leaf base) Handle.X86_64.image.length e.1 := by
  induction run with
  | done => simp at member
  | next edge _ ih =>
    rcases List.mem_cons.mp member with eq | tail
    · exact eq ▸ edge.location
    · exact ih tail

private theorem wrapper_fetched {base : Val} {s t : Cpu} {e : Handle.X86_64.Event}
    (edge : WrapperStep base s t e) : ∃ inst, fetch base s = some inst ∧ t = step inst s := by
  cases edge with
  | exec i _ _ fetched => exact ⟨_, fetched, rfl⟩

private theorem leaf_fetched {base : Val} {s t : Cpu} {e : Handle.X86_64.Event}
    (edge : Handle.X86_64.ObservedStep (leaf base) s t e) :
    ∃ inst, Handle.X86_64.fetch (leaf base) s = some inst ∧ t = step inst s := by
  cases edge with
  | exec i _ fetched => exact ⟨_, fetched, rfl⟩

private theorem wrapper_location {base : Val} {s t : Cpu} {e : Handle.X86_64.Event}
    (edge : WrapperStep base s t e) : Span base image.length e.1 := by
  cases edge with
  | exec i _ pc _ =>
    have valid : ∀ i : Fin 11, offsets[i.val]! < 54 := by decide +kernel
    exact ⟨offsets[i.val]!, valid i, (wrapper_observation_pc _ _).trans pc⟩

theorem Step.unique {base : Val} {s a b : Cpu} {e : Handle.X86_64.Event}
    (apart : Disjoint base image.length (leaf base) Handle.X86_64.image.length)
    (one : Step base s a e) (other : Step base s b e) : a = b := by
  cases one with
  | caller w =>
    cases other with
    | caller w' =>
      obtain ⟨i, decoded, same⟩ := wrapper_fetched w
      obtain ⟨j, decoded', same'⟩ := wrapper_fetched w'
      rw [same, same', Option.some.inj (decoded.symm.trans decoded')]
    | callee there _ => exact False.elim (apart _ (wrapper_location w) there)
  | callee there c =>
    cases other with
    | caller w => exact False.elim (apart _ (wrapper_location w) there)
    | callee _ c' =>
      obtain ⟨i, decoded, same⟩ := leaf_fetched c
      obtain ⟨j, decoded', same'⟩ := leaf_fetched c'
      rw [same, same', Option.some.inj (decoded.symm.trans decoded')]

theorem Retires.unique {base : Val} {s t u : Cpu} {events : List Handle.X86_64.Event}
    (apart : Disjoint base image.length (leaf base) Handle.X86_64.image.length)
    (one : Retires base events s t) (other : Retires base events s u) : t = u := by
  induction one generalizing u with
  | done => cases other; rfl
  | next first rest ih =>
    cases other with
    | next next tail =>
      have same := first.unique apart next
      subst same
      exact ih tail

omit placement in
private theorem slot_bytes (s : Cpu) (i : StackWord) (privateOnly : i ≠ 4) :
    ∀ j : Fin 8, Span (privateStack s) 64 (slot s i + BitVec.ofNat 64 j.val) := by
  have bound : ∀ i : StackWord, i ≠ 4 → offset i + 8 ≤ 64 := by decide +kernel
  intro j
  refine ⟨offset i + j.val, by have := bound i privateOnly; have := j.isLt; omega, ?_⟩
  rw [slot, BitVec.ofNat_add, BitVec.add_assoc]

set_option maxHeartbeats 2000000 in
omit placement in
theorem outside {base : Val} {s : Cpu} {pick : Selection extent} {a : Val}
    (frame : ¬ Span (privateStack s) 64 a) (out : ¬ Span s.regs.rdx 8 a) :
    (returnMemory base s pick).read a = s.mem.read a := by
  have untouched (m : Mem) (i : StackWord) (small : i ≠ 4) :
      (spillSlot base s m i).read a = m.read a := by
    have agree : Agree (spillSlot base s m i) m a 1 := by
      apply Agree.writeWord (fun _ _ => rfl)
      rintro b ⟨j, jn, q⟩ ⟨i', i'n, block⟩
      have zero : j = 0 := by omega
      subst j
      have same : b = a := q.trans (BitVec.add_zero a)
      have hit : Span (privateStack s) 64 b := block.symm ▸ slot_bytes s i small ⟨i', i'n⟩
      exact frame (same ▸ hit)
    exact agree a ⟨0, by decide, by simp⟩
  have keep : Agree (returnMemory base s pick) (spent base s) a 1 := by
    apply Agree.writeWord (fun _ _ => rfl)
    rintro b ⟨i, bound, atB⟩ loc
    have zero : i = 0 := by omega
    subst i
    simp at atB
    exact out (atB ▸ loc)
  calc
    _ = (spent base s).read a := keep _ ⟨0, by decide, by simp⟩
    _ = _ := by
      simp only [spent, List.foldl_cons, List.foldl_nil]
      rw [untouched _ 3 (by decide), untouched _ 2 (by decide), untouched _ 1 (by decide),
        untouched _ 0 (by decide)]

theorem footprint {base : Val} {s : Cpu} {pick : Selection extent} {e : Handle.X86_64.Event}
    (member : e ∈ trace base s pick) {write : Bool} {address : Val} {n : Nat}
    (found : (write, address, n) ∈ e.2) : AuthorizedAccess s pick write address n := by
  have stack (i : StackWord) : ∀ j : Fin 8, Span (privateStack s) 72
      (slot s i + BitVec.ofNat 64 j.val) :=
    fun j => slot_in_frame s i _ ⟨j.val, j.isLt, rfl⟩
  have header : ∀ j : Fin 4, Span s.regs.rdi extent (s.regs.rdi + inputOffset pick +
      BitVec.ofNat 64 j.val) := by
    have localFit := (Libp2p.Slot.record_range pick.table pick.valid pick.inside).2.2.1
    intro j
    unfold inputOffset
    refine ⟨Libp2p.Slot.recordOffset pick.table pick.index + j.val, by have := j.isLt; omega, ?_⟩
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  simp only [trace, List.mem_append, setupTrace, leafTrace] at member
  rcases member with (setup | callee) | tail
  · obtain ⟨i, small, rfl⟩ := List.mem_map.mp setup
    have bound := List.mem_range.mp small
    have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at found
    all_goals try contradiction
    all_goals rcases found with ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr (by rw [← slot0]; exact slot_bytes s 0 (by decide))⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩
    · exact ⟨rfl, Or.inr (by rw [← slot1]; exact slot_bytes s 1 (by decide))⟩
    · exact ⟨rfl, Or.inr (by rw [← slot2]; exact slot_bytes s 2 (by decide))⟩
    · exact ⟨rfl, Or.inr (by intro j; exact (congrArg (fun val => val + BitVec.ofNat 64 j.val) (slot3 s)) ▸ slot_bytes s 3 (by decide) j)⟩
  · obtain ⟨i, small, rfl⟩ := List.mem_map.mp callee
    have bound := List.mem_range.mp small
    have sites : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
        i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by omega
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at found
    all_goals try contradiction
    all_goals rcases found with ⟨rfl, rfl, rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (by rw [← slot0]; exact stack 0))⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (by rw [← slot1]; exact stack 1))⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (by rw [← slot2]; exact stack 2))⟩
    · exact Or.inr ⟨rfl, rfl, header⟩
    · exact ⟨rfl, Or.inl rfl⟩
    · exact Or.inl ⟨rfl, Or.inr (Or.inr (by intro j; exact (slot3 s) ▸ stack 3 j))⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
    rcases tail with rfl | rfl
    · simp at found
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at found
      rcases found with ⟨rfl, rfl, rfl⟩
      exact Or.inl ⟨rfl, Or.inr (Or.inr (by rw [← slot4]; exact stack 4))⟩

theorem trace_public (base : Val) (s t : Cpu) (pick : Selection extent)
    (state : s.regs.rdi = t.regs.rdi) (input : s.regs.rsi = t.regs.rsi)
    (output : s.regs.rdx = t.regs.rdx) (stack : s.regs.rsp = t.regs.rsp) :
    trace base s pick = trace base t pick := by
  simp only [trace, setupTrace, leafTrace, descriptor, frame, privateStack, state, input, output, stack]

end Libp2p.StreamHandle.X86_64
