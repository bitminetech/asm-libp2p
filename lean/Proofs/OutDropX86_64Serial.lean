import Proofs.OutDropX86_64Return

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)
open VarintPut.X86_64 (Observation)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

local instance acceptsSerial (len n : Nat) : Decidable (accepts len n) :=
  inferInstanceAs (Decidable (n ≤ len ∧ len ≤ capacity))

def finalState (s : Cpu) : Cpu :=
  (s.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)

theorem finish {base : Val} {s t : Cpu} (i : Fin 29) (r : i = 26 ∨ i = 28)
    (e : Entry base s) (pc : t.rip = site base i.val) (sp : t.regs.rsp = s.regs.rsp)
    (mem : t.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp)
    (code : HasImage base t.mem) (live : t.ms = none) :
    Step base t (finalState t) (wrapperEvent base s i.val) := by
  have canonicalReturn : canonical (t.mem.readSize .q t.regs.rsp) = true := by
    rw [sp, mem]
    exact e.returnCanonical
  refine wrapperStep i code live pc ?_ ?_
  · rcases r with rfl | rfl
    · exact instructionEffect26 t live canonicalReturn
    · exact instructionEffect28 t live canonicalReturn
  · rcases r with rfl | rfl
    all_goals
      change (⟨t.rip, 1, some (t.regs.rsp,8), none⟩ : Observation) = _
      rw [pc, sp]
      rfl

def Serial (base : Val) (s : Cpu) : Prop :=
  ∃ t, Run base s t ∧ Result s t ∧ ABI s t ∧ ∀ a, ¬ Writable s a → t.mem.read a = s.mem.read a

theorem accepted {base : Val} {s : Cpu} (e : Entry base s)
    (valid : accepts (length s) (count s)) : Serial base s := by
  obtain ⟨t, invokeRun, pc, ok, regs, live, shadow⟩ := invoke e valid
  have done : Completed base s t.mem := shadow
  have sp : t.regs.rsp = slot s 1 := regs.1
  let u := returning base s t 26
  have ret := preservedReturn e valid done
  have code := completedCode e valid done
  have last : Step base u (finalState u) (wrapperEvent base s 26) :=
    finish 26 (Or.inl rfl) e rfl rfl ret code.2 live
  have run : Run base s (finalState u) := by
    unfold Run trace
    rw [if_neg (Nat.not_lt_of_ge valid.2), if_neg (Nat.not_lt_of_ge valid.1)]
    have suffix : Retires base ([20,21,22,23,24,25,26].map (wrapperEvent base s)) t (finalState u) :=
      append (testCopy pc sp ok live code.1) (append (fillResult e valid done live)
        (.next last (.done _)))
    exact append (append (enterCopy e valid) invokeRun) suffix
  refine ⟨finalState u, run, resultPublished e valid done rfl ok, ?_,
    publishedOutside valid done⟩
  refine ⟨ret, rfl, live, ?_⟩
  obtain ⟨_, bx, bp, r12, r13, r14, r15, _⟩ := regs
  intro i member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bx
  · exact bp
  · exact r12
  · exact r13
  · exact r14
  · exact r15

theorem refused {base : Val} {s : Cpu} (e : Entry base s)
    (invalid : ¬ accepts (length s) (count s)) : Serial base s := by
  obtain ⟨t, run, regs, mem, live, _, pc⟩ := precheck e
  rw [if_neg invalid] at pc
  let u := effect 27 t
  have a : Step base t u (wrapperEvent base s 27) := by
    refine wrapperStep 27 (mem.symm ▸ e.wrapperImage) live pc (instructionEffect27 t live) ?_
    change (⟨t.rip, 5, none, none⟩ : Observation) = _
    rw [pc]
    rfl
  have next : u.rip = site base 28 := by
    change t.rip + 5 = _
    rw [pc, site, BitVec.add_assoc]
    rfl
  have sp : u.regs.rsp = s.regs.rsp := by
    change t.regs.rsp = _
    rw [regs]
  have ret : u.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp :=
    congrArg (fun m : Mem => m.readSize .q s.regs.rsp) mem
  have code : HasImage base u.mem := mem.symm ▸ e.wrapperImage
  have b : Step base u (finalState u) (wrapperEvent base s 28) :=
    finish 28 (Or.inr rfl) e next sp ret code live
  let v := finalState u
  have path : Run base s v := by
    unfold Run trace
    by_cases large : capacity < length s
    · rw [if_pos large] at run ⊢
      exact append run (.next a (.next b (.done _)))
    · have over : length s < count s :=
        Nat.lt_of_not_ge fun ok => invalid ⟨ok, Nat.le_of_not_gt large⟩
      rw [if_neg large] at run ⊢
      rw [if_pos over]
      exact append run (.next a (.next b (.done _)))
  have same : v.mem = s.mem := mem
  refine ⟨v, path, ?_, ?_, fun a _ => by rw [same]⟩
  · obtain ⟨bad, len, unchanged⟩ := rejected (before := bytes s) invalid
    unfold Result
    rw [bad, len, unchanged, same]
    refine ⟨rfl, ?_, fun _ => rfl⟩
    simp only [length, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · refine ⟨?_, congrArg (fun x => x + 8#64) sp, live, ?_⟩
    · change u.mem.readSize .q u.regs.rsp = _
      rw [sp, ret]
    · intro i member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [v, finalState, u, effect, Cpu.setReg, Cpu.setRip, Regs.get, Regs.set, regs]

theorem serial {base : Val} {s : Cpu} (e : Entry base s) : Serial base s := by
  by_cases ok : accepts (length s) (count s)
  · exact accepted e ok
  · exact refused e ok

end Libp2p.OutDrop.X86_64
