import Proofs.QCloseX86_64Properties

namespace Libp2p.QClose.X86_64

open X86
open MplexHeader (Span subspan)
open VarintLength.X86_64 (writeN_outside)

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

private theorem stack_access {s : Cpu} {q : Input} (w : Bool) (i : Nat)
    (small : 8 * i + 8 ≤ if w then 48 else 56) : Authorized s q w (slot s i) 8 := by
  intro j hj
  have there : Span (slot s i) 8 (slot s i + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
  cases w <;> simp at small
  · exact .inl (subspan (by omega) there)
  · exact .inl (subspan (by omega) there)

private theorem state_access {s : Cpu} {q : Input} (w : Bool) (i : Nat)
    (small : i + 8 ≤ q.header.size.toNat) (ready : w = true → q.fits) :
    Authorized s q w (queueWord s i) 8 := by
  intro j hj
  have there : Span (queueWord s i) 8 (queueWord s i + BitVec.ofNat 64 j) := ⟨j, hj, rfl⟩
  cases w
  · exact .inr (.inr (subspan (by omega) there))
  · exact .inr ⟨ready rfl, subspan (by omega) there⟩

private theorem input_access (s : Cpu) (q : Input) : Authorized s q false s.regs.rsi 8 :=
  fun j hj => .inr (.inl ⟨j, hj, rfl⟩)

private theorem initial_access {base : Addr} {s : Cpu} {q : Input} {ev : Event}
    (member : ev ∈ setupTrace base s) {w p n} (a : (w, p, n) ∈ ev.2) :
    Authorized s q w p n := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp member
  dsimp only at a
  split at a
  all_goals try simp only [List.mem_singleton, Prod.mk.injEq] at a
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact input_access s q
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact stack_access true 4 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact stack_access true 5 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact stack_access true 1 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact stack_access true 2 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    rw [resumeSlot]
    exact stack_access true 0 (by decide)
  · exact (List.not_mem_nil a).elim

private theorem read_bound (q : Input) (e : QRoom.EventListCapacity q.header) :
    24 ≤ q.header.size.toNat := Nat.le_trans (by decide : 24 ≤ QRoom.headerBytes)
      (by have := e.2.1; omega)

private theorem leaf_active {q : Input} (e : QRoom.EventListCapacity q.header)
    (i : Nat) (member : i ∈ QEvent.X86_64.path (reservation q)) (large : 11 ≤ i) (small : i ≤ 15) :
    q.fits := by
  by_cases yes : q.fits
  · exact yes
  · have no : ¬ (reservation q).enough := fun y => yes ((reservation_fits q e).mp y)
    simp [QEvent.X86_64.path, no, List.mem_append] at member
    omega

private theorem nested_access {base : Addr} {s : Cpu} {q : Input} {ev : Event}
    (e : Entry base s q) (member : ev ∈ leafTrace base s q)
    {w p n} (a : (w, p, n) ∈ ev.2) : Authorized s q w p n := by
  obtain ⟨i, path, rfl⟩ := List.mem_map.mp member
  have room := read_bound q e.queueLayout
  dsimp only at a
  split at a
  all_goals try simp only [List.mem_singleton, Prod.mk.injEq] at a
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact stack_access false 1 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact stack_access false 2 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact state_access false 0 (by omega) (fun h => Bool.noConfusion h)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact state_access false 16 (by omega) (fun h => Bool.noConfusion h)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact state_access true 16 (by omega) (fun _ => leaf_active e.queueLayout 11 path (by decide) (by decide))
  · obtain ⟨rfl, rfl, rfl⟩ := a
    have yes := leaf_active e.queueLayout 12 path (by decide) (by decide)
    have fit : (reservation q).offset + 32 ≤ q.header.size.toNat := yes
    exact state_access true (reservation q).last (by rw [reservation_last]; omega) (fun _ => yes)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    have yes := leaf_active e.queueLayout 13 path (by decide) (by decide)
    have fit : (reservation q).offset + 32 ≤ q.header.size.toNat := yes
    exact state_access true (reservation q).offset (by omega) (fun _ => yes)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    have yes := leaf_active e.queueLayout 14 path (by decide) (by decide)
    have fit : (reservation q).offset + 32 ≤ q.header.size.toNat := yes
    exact state_access true ((reservation q).offset + 8) (by omega) (fun _ => yes)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    exact stack_access true 3 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    rw [resumeSlot]; exact stack_access false 0 (by decide)
  · obtain ⟨rfl, rfl, rfl⟩ := a
    rw [resumeSlot]; exact stack_access false 0 (by decide)
  · exact (List.not_mem_nil a).elim

private theorem final_access {base : Addr} {s : Cpu} {q : Input} {ev : Event}
    (member : ev ∈ returnTrace base s q) {w p n} (a : (w, p, n) ∈ ev.2) :
    Authorized s q w p n := by
  by_cases fit : q.fits
  · simp only [returnTrace, if_pos fit, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals try simp only [List.mem_singleton, Prod.mk.injEq] at a
    all_goals try exact (List.not_mem_nil a).elim
    · obtain ⟨rfl, rfl, rfl⟩ := a
      exact stack_access false 3 (by decide)
    · obtain ⟨rfl, rfl, rfl⟩ := a
      exact stack_access false 4 (by decide)
    · obtain ⟨rfl, rfl, rfl⟩ := a
      exact stack_access false 5 (by decide)
    · obtain ⟨rfl, rfl, rfl⟩ := a
      exact state_access true ((reservation q).offset + 16) (connection_fits q fit) (fun _ => fit)
    · obtain ⟨rfl, rfl, rfl⟩ := a
      rw [← original_rsp]; exact stack_access false 6 (by decide)
  · simp only [returnTrace, if_neg fit, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    all_goals try exact (List.not_mem_nil a).elim
    simp only [List.mem_singleton, Prod.mk.injEq] at a
    obtain ⟨rfl, rfl, rfl⟩ := a
    rw [← original_rsp]; exact stack_access false 6 (by decide)

theorem trace_access {base : Addr} {s : Cpu} {q : Input} (e : Entry base s q) :
    ∀ ev ∈ fullTrace base s q, ∀ w p n, (w, p, n) ∈ ev.2 → Authorized s q w p n := by
  intro ev member w p n a
  simp only [fullTrace, List.mem_append] at member
  rcases member with (setup | leaf) | suffix
  · exact initial_access setup a
  · exact nested_access e leaf a
  · exact final_access suffix a

private theorem word_outside (m : Mem) (p v a : Addr) (out : ¬ Span p 8 a) :
    (m.writeSize .q p v).read a = m.read a :=
  writeN_outside m p a v 8 (fun i hi hit => out ⟨i, hi, hit⟩)

theorem final_frame {base : Addr} {s : Cpu} {q : Input} (e : Entry base s q) (a : Addr)
    (out : ¬ FrameWrite s q a) : (finalMemory base s q).read a = s.mem.read a := by
  have stack (i : Nat) (small : 8*i+8 ≤ 48) (m : Mem) (v : Val) :
      (m.writeSize .q (slot s i) v).read a = m.read a :=
    word_outside _ _ _ _ (fun h => out (.inl (subspan small h)))
  have setup : (stackWrites base s q s.mem).read a = s.mem.read a := by
    unfold stackWrites
    rw [resumeSlot]
    rw [stack 0 (by decide), stack 2 (by decide), stack 1 (by decide),
      stack 5 (by decide), stack 4 (by decide)]
  by_cases yes : q.fits
  · have room := read_bound q e.queueLayout
    have bound : (reservation q).offset + 32 ≤ q.header.size.toNat := yes
    have word (i : Nat) (fits : i + 8 ≤ q.header.size.toNat) (m : Mem) (v : Val) :
        (m.writeSize .q (queueWord s i) v).read a = m.read a :=
      word_outside _ _ _ _ (fun h => out (.inr ⟨yes, subspan fits h⟩))
    simp only [finalMemory, reference, if_pos yes]
    have start : QRoom.headerBytes + q.header.count.toNat = (reservation q).offset := rfl
    rw [start, word _ (by omega), stack 3 (by decide), word _ (by omega), word _ (by omega),
      word _ (by omega), word 16 (by omega)]
    exact setup
  · simpa only [finalMemory, reference, if_neg yes] using setup

end Libp2p.QClose.X86_64
