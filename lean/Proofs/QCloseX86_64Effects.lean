import Proofs.QCloseX86_64Access

namespace Libp2p.QClose.X86_64

open X86
open VarintLength.X86_64 (ambient)

def Kept (s t : Cpu) : Prop :=
  t.oracle.bits = s.oracle.bits ∧ ambient t = ambient s ∧
    ∀ r, Preserved r → t.regs.get r = s.regs.get r

theorem Kept.trans {s t u : Cpu} (st : Kept s t) (tu : Kept t u) : Kept s u :=
  ⟨tu.1.trans st.1, tu.2.1.trans st.2.1, fun r h => (tu.2.2 r h).trans (st.2.2 r h)⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
private theorem wrapper_kept (s : Cpu) (running : s.ms = none) (site : Fin 17) :
    Kept s (step instructions[site.val]! s) := by
  obtain ⟨i, bound⟩ := site
  have sites' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 := by omega
  rcases sites' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Kept, instructions, sites, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.getElem!_cons_succ, List.getElem!_cons_zero, ambient]
    simp only [step, Cpu.stopped, Op.lockIllegal, Op.anyLocked, Op.lockable, running, Bool.false_or, Bool.or_false, Bool.not_false,
      Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte, wellFormed2, Operand.isMem, Cpu.push, Cpu.halt,
      Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.writeMem, Cpu.readMem, Cpu.setReg, Cpu.setRip,
      Cpu.setFlags, Cpu.undefBit, Ea.addr, Ea.offset]
  all_goals try
    (by_cases z : s.flags.zf = true <;>
      simp only [Cc.eval, z, Bool.not_true, Bool.not_false, Bool.false_eq_true, if_true, if_false,
        Bool.eq_false_iff] at *)
  all_goals
    simp only [Option.isSome_none, Bool.false_eq_true, if_false, Cpu.halt, running, Cpu.setRipChecked]
  all_goals try
    (by_cases h : canonical (s.rip + 5#64 + (-127 : Val)) = true <;>
      simp only [h, if_true, if_false, Cpu.halt, running])
  all_goals try
    (by_cases h : canonical (s.rip + 2#64 + (20 : Val)) = true <;>
      simp only [h, if_true, if_false, Cpu.halt, running])
  all_goals try
    (by_cases h : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true <;> simp only [h, if_true, if_false])
  all_goals
    refine ⟨by first | rfl | trivial, by first | rfl | trivial, ?_⟩
    intro r h
    cases r <;> simp_all [Preserved, Regs.get, Regs.set]

private theorem nested_kept {base : Val} {s : Cpu} {q : Input} (entry : Entry base s q)
    {mid : Cpu} (run : QEvent.X86_64.Run (callee base) (afterSetup s) (reservation q) mid) :
    Kept (afterSetup s) mid := by
  have ent := leaf_entry entry
  obtain ⟨other, proof, _, oracle, disclosure⟩ := QEvent.X86_64.equal.effects _ _ _ ent
  obtain ⟨ret, law, _, _, _, regs⟩ := QEvent.X86_64.equal.abi _ _ _ ent
  have sameOther := sameLeaf ent run proof
  have sameRet := sameLeaf ent run law
  subst other ret
  refine ⟨oracle, disclosure, ?_⟩
  intro r old
  apply regs
  cases r <;> simp_all [Preserved]

private theorem plain_run {base : Val} {s t : Cpu} {es : List Event}
    (run : Retires base es s t) (wrapper : ∀ e ∈ es, MplexHeader.Span base image.length e.1) :
    Kept s t := by
  induction run with
  | done => exact ⟨rfl, rfl, fun _ _ => rfl⟩
  | @next start middle event rest final one _ ih =>
    have first := wrapper _ List.mem_cons_self
    have effect : Kept start middle := by
      cases one with
      | caller i running _ _ => exact wrapper_kept _ running i
      | callee inside _ => exact False.elim (code_separate base _ first inside)
    exact effect.trans (ih (fun e found => wrapper e (List.mem_cons_of_mem _ found)))

private theorem setup_sites (base : Val) (s : Cpu) :
    ∀ e ∈ setupTrace base s, MplexHeader.Span base image.length e.1 := by
  intro ev inside
  obtain ⟨i, path, rfl⟩ := List.mem_map.mp inside
  have all : ∀ j : Fin 9, offsets[j.val]! < image.length := by decide +kernel
  exact ⟨_, all ⟨i, List.mem_range.mp path⟩, rfl⟩

private theorem suffix_sites (base : Val) (s : Cpu) (q : Input) :
    ∀ e ∈ returnTrace base s q, MplexHeader.Span base image.length e.1 := by
  have row : ∀ i : Fin 17, MplexHeader.Span base image.length (site base i.val) := by
    intro i
    exact ⟨offsets[i.val]!, (show ∀ j : Fin 17, offsets[j.val]! < image.length from by decide +kernel) i, rfl⟩
  intro e he
  by_cases fits : q.fits
  · simp only [returnTrace, if_pos fits, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact row 9
    · exact row 10
    · exact row 11
    · exact row 12
    · exact row 13
    · exact row 14
    · exact row 15
    · exact row 16
  · simp only [returnTrace, if_neg fits, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact row 9
    · exact row 10
    · exact row 15
    · exact row 16

theorem serial_kept {base : Val} {s : Cpu} {q : Input} (entry : Entry base s q) :
    ∃ final, Run base s q final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧
      final.regs.rsp = s.regs.rsp + 8#64 ∧ final.regs.rax = status q ∧ final.mem = finalMemory base s q ∧
      Kept s final := by
  obtain ⟨setup, _⟩ := setup_effect entry
  obtain ⟨mid, nested, pc, live, sp, status, mem, exactLeaf⟩ := leaf_run entry
  obtain ⟨final, returned, end₁, end₂, end₃, end₄, end₅⟩ := return_run entry pc live sp status mem
  refine ⟨final, append_trace (append_trace setup nested) returned, end₁, end₂, end₃, end₄, end₅, ?_⟩
  exact (plain_run setup (setup_sites base s)).trans
    ((nested_kept entry exactLeaf).trans (plain_run returned (suffix_sites base s q)))

end Libp2p.QClose.X86_64
