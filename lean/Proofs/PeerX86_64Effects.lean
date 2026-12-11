import Proofs.PeerX86_64Properties

namespace Libp2p.Peer.X86_64

open X86
open VarintLength.X86_64 (ambient)

variable [placement : Placement]

def Kept (s t : Cpu) : Prop :=
  t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s ∧
    ∀ r, Preserved r → t.regs.get r = s.regs.get r

omit placement in
theorem Kept.trans {s t u : Cpu} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨tu.1.trans st.1, tu.2.1.trans st.2.1, fun r h => (tu.2.2 r h).trans (st.2.2 r h)⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
private theorem wrapper_kept (s : Cpu) (running : s.ms = none) (site : Fin 25) :
    Kept s (step instructions[site.val]! s) := by
  obtain ⟨i, bound⟩ := site
  have sites' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 := by omega
  rcases sites' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try
    (change Kept s (step ⟨.jcc .e 18, 2⟩ s)
     rw [branch_absent s running]
     split
     · unfold Cpu.setRipChecked
       split
       · exact ⟨rfl, rfl, fun _ _ => rfl⟩
       · simp only [Cpu.halt, running]
         exact ⟨rfl, rfl, fun _ _ => rfl⟩
     · exact ⟨rfl, rfl, fun _ _ => rfl⟩)
  all_goals
    simp only [Kept, instructions, sites, setup, finish, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, ambient]
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, running, Bool.false_or, Bool.or_false, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, wellFormed2, Operand.isMem, Cpu.push, Cpu.halt,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.readMem, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Cpu.undefBit, Ea.addr, Ea.offset]
  all_goals try
    (by_cases h : canonical (s.rip + 5#64 + callDelta) = true <;> simp only [h, if_true, if_false])
  all_goals try
    (by_cases h : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true <;> simp only [h, if_true, if_false])
  all_goals try
    (by_cases b : s.flags.zf = true <;> simp [Cc.eval, b, Cpu.setReg, Cpu.setRip])
  all_goals
    try refine ⟨rfl, rfl, ?_⟩
    intro r h
    cases r <;> simp_all [Preserved, Regs.get, Regs.set]

private theorem wrapper_pc {base : Val} {s t : Cpu} {e : Slot.X86_64.Event}
    (edge : WrapperStep base s t e) : Kept s t := by
  cases edge with
  | exec i running _ _ => exact wrapper_kept s running i

theorem Retires.kept {base : Val} {s t : Cpu} {events : List Slot.X86_64.Event}
    (run : Retires base events s t)
    (callee : ∀ e ∈ events, ¬ MplexHeader.Span (leaf base) Slot.X86_64.image.length e.1) :
    Kept s t := by
  induction run with
  | done => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | @next before middle _ event _ edge rest later =>
    have kept : Kept before middle := by
      cases edge with
      | caller wrap => exact wrapper_pc wrap
      | callee there _ => exact False.elim (callee _ List.mem_cons_self there)
    exact kept.trans (later fun e h => callee e (List.mem_cons_of_mem _ h))

theorem callable_kept {base : Val} {s : Cpu} {g : Geometry}
    (entry : Entry base s extent g) : Kept s (finalState s g) := by
  have noLeaf {event : Slot.X86_64.Event} (inside : MplexHeader.Span base image.length event.1) :
      ¬ MplexHeader.Span (leaf base) Slot.X86_64.image.length event.1 :=
    entry.codeSeparate _ inside
  have setupKept : Kept s (afterSetup s) := by
    apply (checked_setup entry).1.kept
    intro e found
    obtain ⟨i, small, rfl⟩ := List.mem_map.mp found
    have valid : ∀ j : Fin 12, offsets[j.val]! < 108 := by decide +kernel
    exact noLeaf ⟨_, valid ⟨i, List.mem_range.mp small⟩, rfl⟩
  obtain ⟨_, _, _, _, _, _, ambientLeaf, oracle, regs⟩ := Slot.X86_64.refinement (leaf_entry entry)
  have leafKept : Kept (afterSetup s) (afterCall s g) :=
    ⟨oracle, ambientLeaf, fun r keep => regs r (by
      intro slotClobber
      apply keep
      cases r <;> simp_all [Preserved])⟩
  have suffixKept : Kept (afterCall s g) (finalState s g) := by
    apply (wrapper_suffix entry).1.kept
    intro e found
    apply noLeaf
    simp only [returnTrace, List.mem_append] at found
    rcases found with (start | gate) | tail
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at start
      rcases start with rfl | rfl | rfl
      · exact ⟨65, by change _ < 108; decide, rfl⟩
      · exact ⟨70, by change _ < 108; decide, rfl⟩
      · exact ⟨73, by change _ < 108; decide, rfl⟩
    · split at gate
      · simp at gate
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at gate
        rcases gate with rfl | rfl | rfl | rfl | rfl
        · exact ⟨75, by change _ < 108; decide, rfl⟩
        · exact ⟨80, by change _ < 108; decide, rfl⟩
        · exact ⟨83, by change _ < 108; decide, rfl⟩
        · exact ⟨85, by change _ < 108; decide, rfl⟩
        · exact ⟨89, by change _ < 108; decide, rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
      rcases tail with rfl | rfl | rfl | rfl | rfl
      · exact ⟨93, by change _ < 108; decide, rfl⟩
      · exact ⟨98, by change _ < 108; decide, rfl⟩
      · exact ⟨101, by change _ < 108; decide, rfl⟩
      · exact ⟨103, by change _ < 108; decide, rfl⟩
      · exact ⟨107, by change _ < 108; decide, rfl⟩
  exact setupKept.trans (leafKept.trans suffixKept)

end Libp2p.Peer.X86_64
