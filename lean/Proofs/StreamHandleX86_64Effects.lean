import Proofs.StreamHandleX86_64Properties

namespace Libp2p.StreamHandle.X86_64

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
private theorem wrapper_kept (s : Cpu) (running : s.ms = none) (site : Fin 11) :
    Kept s (step instructions[site.val]! s) := by
  obtain ⟨i, bound⟩ := site
  have sites' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases sites' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  all_goals
    refine ⟨rfl, rfl, ?_⟩
    intro r h
    cases r <;> simp_all [Preserved, Regs.get, Regs.set]

private theorem wrapper_pc {base : Val} {s t : Cpu} {e : Handle.X86_64.Event}
    (edge : WrapperStep base s t e) : Kept s t := by
  cases edge with
  | exec i running _ _ => exact wrapper_kept s running i

theorem callable_kept {base : Val} {s : Cpu} {pick : Selection extent}
    (entry : Entry base s extent pick) : Kept s (finalState s) := by
  obtain ⟨setup, _, _, _, _, _, _, _⟩ := checked_setup entry
  have setupKept : Kept s (afterSetup s) := by
    have lift {s t : Cpu} {es : List Handle.X86_64.Event}
        (edges : Retires base es s t)
        (within : ∀ e ∈ es, MplexHeader.Span base image.length e.1) : Kept s t := by
      induction edges with
      | done => exact ⟨rfl, rfl, fun _ _ => rfl⟩
      | @next before middle _ _ _ edge rest later =>
        have nextKept : Kept before middle := by
          cases edge with
          | caller main => exact wrapper_pc main
          | callee there _ => exact False.elim (entry.codeSeparate _ (within _ List.mem_cons_self) there)
        exact nextKept.trans (later (fun e h => within e (List.mem_cons_of_mem _ h)))
    apply lift setup
    intro e found
    obtain ⟨i, small, rfl⟩ := List.mem_map.mp found
    have valid : ∀ j : Fin 9, offsets[j.val]! < 54 := by decide +kernel
    exact ⟨_, valid ⟨i, List.mem_range.mp small⟩, rfl⟩
  obtain ⟨_, _, _, _, still, _, ambientLeaf, oracle, regs⟩ := Handle.X86_64.refinement (leaf_entry entry)
  have leafKept : Kept (afterSetup s) (afterCall s) :=
    ⟨oracle, ambientLeaf, fun r keep => regs r (by
      simp only [Preserved, List.mem_cons, List.not_mem_nil, or_false] at keep ⊢
      exact fun h => keep (h.elim Or.inl (fun rest => Or.inr (rest.elim Or.inl (fun last => Or.inr (Or.inr last))))))⟩
  have adjusted : Kept (afterCall s) (afterAdjust s) := wrapper_kept _ still 9
  have nextLive : (afterAdjust s).ms = none :=
    (MplexHeader.X86_64.add_effect (afterCall s) still .rsp 56).2.2.2
  exact setupKept.trans (leafKept.trans (adjusted.trans (wrapper_kept _ nextLive 10)))

end Libp2p.StreamHandle.X86_64
