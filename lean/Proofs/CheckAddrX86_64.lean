import Proofs.CheckAddrX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.CheckAddr.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

private theorem observeAt {base state stack : Val} {s : Cpu} (i : Fin 10)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (event : observation s instructions[i.val]! = eventAt base state stack i.val) :
    ObservedStep base s (step instructions[i.val]! s) (eventAt base state stack i.val) := by
  rw [← event]
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched ⊢
  exact .exec ⟨i, bound⟩ running fetched

private theorem observedAt {base state stack : Val} {s t : Cpu} (i : Fin 10)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (executed : step instructions[i.val]! s = t)
    (event : observation s instructions[i.val]! = eventAt base state stack i.val) :
    ObservedStep base s t (eventAt base state stack i.val) :=
  executed ▸ observeAt i running fetched event

private theorem runNext {base : Val} {s t final : Cpu} {i : Instr} {n : Nat}
    (running : s.ms = none) (fetched : fetch base s = some i)
    (executed : step i s = t) (tail : Runs base n t final) : Runs base (n + 1) s final :=
  .step running fetched (executed.symm ▸ tail)

private theorem effect_keeps (s : Cpu) (i : Fin 10) (r : GPR)
    (keep : r ∉ ([.rax, .rcx, .rdx, .rsp] : List GPR)) :
    (effect i s).regs.get r = s.regs.get r := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    cases r <;> try solve | simp at keep
    all_goals rfl

private theorem effect_frame (s : Cpu) (i : Fin 10) :
    ambient (effect i s) = ambient s ∧ (effect i s).oracle.bits = s.oracle.bits := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem effect_mem (s : Cpu) (i : Fin 10) :
    (effect i s).mem = s.mem := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem effect_running (s : Cpu) (i : Fin 10) : (effect i s).ms = s.ms := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem image_kept (base : Val) (s : Cpu) (i : Fin 10)
    (loaded : ImageLoaded base s.mem) : ImageLoaded base (effect i s).mem := by
  rw [effect_mem s i]
  exact loaded

private theorem effect_keeps_stack (s : Cpu) (i : Fin 10) (noReturn : i.val ≠ 9) :
    (effect i s).regs.rsp = s.regs.rsp := by
  obtain ⟨i, bound⟩ := i
  change i ≠ 9 at noReturn
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl


set_option maxHeartbeats 15000000 in
set_option maxRecDepth 8000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final, Runs base 10 s final ∧ Retires base (callTrace base s) s final ∧
      final.regs.rax = referenceStatus s ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs.rsp = s.regs.rsp + 8 ∧ final.ms = none ∧ final.mem = s.mem ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rdx, .rsp] : List GPR) → final.regs.get r = s.regs.get r) ∧
      ambient final = ambient s ∧ final.oracle.bits = s.oracle.bits := by
  let a0 := s
  let a1 := effect 0 a0
  let a2 := effect 1 a1
  let a3 := effect 2 a2
  let a4 := effect 3 a3
  let a5 := effect 4 a4
  let a6 := effect 5 a5
  let a7 := effect 6 a6
  let a8 := effect 7 a7
  let a9 := effect 8 a8
  let a10 := effect 9 a9
  let event := eventAt base s.regs.rdi s.regs.rsp
  have image0 : ImageLoaded base a0.mem := entry.loaded
  have image1 : ImageLoaded base a1.mem := image_kept base a0 0 image0
  have image2 : ImageLoaded base a2.mem := image_kept base a1 1 image1
  have image3 : ImageLoaded base a3.mem := image_kept base a2 2 image2
  have image4 : ImageLoaded base a4.mem := image_kept base a3 3 image3
  have image5 : ImageLoaded base a5.mem := image_kept base a4 4 image4
  have image6 : ImageLoaded base a6.mem := image_kept base a5 5 image5
  have image7 : ImageLoaded base a7.mem := image_kept base a6 6 image6
  have image8 : ImageLoaded base a8.mem := image_kept base a7 7 image7
  have image9 : ImageLoaded base a9.mem := image_kept base a8 8 image8
  have running0 : a0.ms = none := entry.running
  have running1 : a1.ms = none := (effect_running a0 0).trans running0
  have running2 : a2.ms = none := (effect_running a1 1).trans running1
  have running3 : a3.ms = none := (effect_running a2 2).trans running2
  have running4 : a4.ms = none := (effect_running a3 3).trans running3
  have running5 : a5.ms = none := (effect_running a4 4).trans running4
  have running6 : a6.ms = none := (effect_running a5 5).trans running5
  have running7 : a7.ms = none := (effect_running a6 6).trans running6
  have running8 : a8.ms = none := (effect_running a7 7).trans running7
  have running9 : a9.ms = none := (effect_running a8 8).trans running8
  have running10 : a10.ms = none := (effect_running a9 9).trans running9
  have mem0 : a0.mem = s.mem := rfl
  have mem1 : a1.mem = s.mem := (effect_mem a0 0).trans mem0
  have mem2 : a2.mem = s.mem := (effect_mem a1 1).trans mem1
  have mem3 : a3.mem = s.mem := (effect_mem a2 2).trans mem2
  have mem4 : a4.mem = s.mem := (effect_mem a3 3).trans mem3
  have mem5 : a5.mem = s.mem := (effect_mem a4 4).trans mem4
  have mem6 : a6.mem = s.mem := (effect_mem a5 5).trans mem5
  have mem7 : a7.mem = s.mem := (effect_mem a6 6).trans mem6
  have mem8 : a8.mem = s.mem := (effect_mem a7 7).trans mem7
  have mem9 : a9.mem = s.mem := (effect_mem a8 8).trans mem8
  have mem10 : a10.mem = s.mem := (effect_mem a9 9).trans mem9
  have rsp0 : a0.regs.rsp = s.regs.rsp := rfl
  have rsp1 : a1.regs.rsp = s.regs.rsp := (effect_keeps_stack a0 0 (by decide)).trans rsp0
  have rsp2 : a2.regs.rsp = s.regs.rsp := (effect_keeps_stack a1 1 (by decide)).trans rsp1
  have rsp3 : a3.regs.rsp = s.regs.rsp := (effect_keeps_stack a2 2 (by decide)).trans rsp2
  have rsp4 : a4.regs.rsp = s.regs.rsp := (effect_keeps_stack a3 3 (by decide)).trans rsp3
  have rsp5 : a5.regs.rsp = s.regs.rsp := (effect_keeps_stack a4 4 (by decide)).trans rsp4
  have rsp6 : a6.regs.rsp = s.regs.rsp := (effect_keeps_stack a5 5 (by decide)).trans rsp5
  have rsp7 : a7.regs.rsp = s.regs.rsp := (effect_keeps_stack a6 6 (by decide)).trans rsp6
  have rsp8 : a8.regs.rsp = s.regs.rsp := (effect_keeps_stack a7 7 (by decide)).trans rsp7
  have rsp9 : a9.regs.rsp = s.regs.rsp := (effect_keeps_stack a8 8 (by decide)).trans rsp8
  have ret : a9.mem.readSize .q a9.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [mem9, rsp9]
  have pc0 : a0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a1.rip = base + 3#64 := by
    change a0.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : a2.rip = base + 7#64 := by
    change a1.rip + 4#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : a3.rip = base + 11#64 := by
    change a2.rip + 4#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : a4.rip = base + 15#64 := by
    change a3.rip + 4#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : a5.rip = base + 19#64 := by
    change a4.rip + 4#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : a6.rip = base + 21#64 := by
    change a5.rip + 2#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : a7.rip = base + 24#64 := by
    change a6.rip + 3#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : a8.rip = base + 27#64 := by
    change a7.rip + 3#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : a9.rip = base + 29#64 := by
    change a8.rip + 2#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have f0 := fetch_site base a0 0 (by decide) image0 pc0
  have h0 : step instructions[0]! a0 = a1 :=
    instruction_effect 0 a0 running0 (fun bad => False.elim ((by decide : (0 : Nat) ≠ 9) bad))
  have o0 : ObservedStep base a0 a1 (event 0) := by
    refine observedAt 0 (s := a0) running0 f0 h0 ?_
    change (a0.rip, [(false, s.regs.rdi + 0#64 + 0#64, 8)]) = _
    rw [pc0, BitVec.add_zero s.regs.rdi, BitVec.add_zero s.regs.rdi]
    rfl
  have f1 := fetch_site base a1 1 (by decide) image1 pc1
  have h1 : step instructions[1]! a1 = a2 :=
    instruction_effect 1 a1 running1 (fun bad => False.elim ((by decide : (1 : Nat) ≠ 9) bad))
  have o1 : ObservedStep base a1 a2 (event 1) := by
    refine observedAt 1 (s := a1) running1 f1 h1 ?_
    change (a1.rip, [(false, s.regs.rdi + 0#64 + 8#64, 8)]) = _
    rw [pc1]
    simp only [BitVec.add_zero]
    rfl
  have f2 := fetch_site base a2 2 (by decide) image2 pc2
  have h2 : step instructions[2]! a2 = a3 :=
    instruction_effect 2 a2 running2 (fun bad => False.elim ((by decide : (2 : Nat) ≠ 9) bad))
  have o2 : ObservedStep base a2 a3 (event 2) := by
    refine observedAt 2 (s := a2) running2 f2 h2 ?_
    change (a2.rip, []) = _
    rw [pc2]
    rfl
  have f3 := fetch_site base a3 3 (by decide) image3 pc3
  have h3 : step instructions[3]! a3 = a4 :=
    instruction_effect 3 a3 running3 (fun bad => False.elim ((by decide : (3 : Nat) ≠ 9) bad))
  have o3 : ObservedStep base a3 a4 (event 3) := by
    refine observedAt 3 (s := a3) running3 f3 h3 ?_
    change (a3.rip, []) = _
    rw [pc3]
    rfl
  have f4 := fetch_site base a4 4 (by decide) image4 pc4
  have h4 : step instructions[4]! a4 = a5 :=
    instruction_effect 4 a4 running4 (fun bad => False.elim ((by decide : (4 : Nat) ≠ 9) bad))
  have o4 : ObservedStep base a4 a5 (event 4) := by
    refine observedAt 4 (s := a4) running4 f4 h4 ?_
    change (a4.rip, []) = _
    rw [pc4]
    rfl
  have f5 := fetch_site base a5 5 (by decide) image5 pc5
  have h5 : step instructions[5]! a5 = a6 :=
    instruction_effect 5 a5 running5 (fun bad => False.elim ((by decide : (5 : Nat) ≠ 9) bad))
  have o5 : ObservedStep base a5 a6 (event 5) := by
    refine observedAt 5 (s := a5) running5 f5 h5 ?_
    change (a5.rip, []) = _
    rw [pc5]
    rfl
  have f6 := fetch_site base a6 6 (by decide) image6 pc6
  have h6 : step instructions[6]! a6 = a7 :=
    instruction_effect 6 a6 running6 (fun bad => False.elim ((by decide : (6 : Nat) ≠ 9) bad))
  have o6 : ObservedStep base a6 a7 (event 6) := by
    refine observedAt 6 (s := a6) running6 f6 h6 ?_
    change (a6.rip, []) = _
    rw [pc6]
    rfl
  have f7 := fetch_site base a7 7 (by decide) image7 pc7
  have h7 : step instructions[7]! a7 = a8 :=
    instruction_effect 7 a7 running7 (fun bad => False.elim ((by decide : (7 : Nat) ≠ 9) bad))
  have o7 : ObservedStep base a7 a8 (event 7) := by
    refine observedAt 7 (s := a7) running7 f7 h7 ?_
    change (a7.rip, []) = _
    rw [pc7]
    rfl
  have f8 := fetch_site base a8 8 (by decide) image8 pc8
  have h8 : step instructions[8]! a8 = a9 :=
    instruction_effect 8 a8 running8 (fun bad => False.elim ((by decide : (8 : Nat) ≠ 9) bad))
  have o8 : ObservedStep base a8 a9 (event 8) := by
    refine observedAt 8 (s := a8) running8 f8 h8 ?_
    change (a8.rip, []) = _
    rw [pc8]
    rfl
  have f9 := fetch_site base a9 9 (by decide) image9 pc9
  have h9 : step instructions[9]! a9 = a10 :=
    instruction_effect 9 a9 running9 (fun _ => ret.symm ▸ entry.returnCanonical)
  have o9 : ObservedStep base a9 a10 (event 9) := by
    refine observedAt 9 (s := a9) running9 f9 h9 ?_
    change (a9.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc9]
    rfl
  have trace10 : Retires base [] a10 a10 := .done a10
  have run10 : Runs base 0 a10 a10 := .refl a10
  have trace9 : Retires base ((path.drop 9).map event) a9 a10 :=
    .next o9 trace10
  have run9 : Runs base 1 a9 a10 :=
    runNext running9 f9 h9 run10
  have trace8 : Retires base ((path.drop 8).map event) a8 a10 :=
    .next o8 trace9
  have run8 : Runs base 2 a8 a10 :=
    runNext running8 f8 h8 run9
  have trace7 : Retires base ((path.drop 7).map event) a7 a10 :=
    .next o7 trace8
  have run7 : Runs base 3 a7 a10 :=
    runNext running7 f7 h7 run8
  have trace6 : Retires base ((path.drop 6).map event) a6 a10 :=
    .next o6 trace7
  have run6 : Runs base 4 a6 a10 :=
    runNext running6 f6 h6 run7
  have trace5 : Retires base ((path.drop 5).map event) a5 a10 :=
    .next o5 trace6
  have run5 : Runs base 5 a5 a10 :=
    runNext running5 f5 h5 run6
  have trace4 : Retires base ((path.drop 4).map event) a4 a10 :=
    .next o4 trace5
  have run4 : Runs base 6 a4 a10 :=
    runNext running4 f4 h4 run5
  have trace3 : Retires base ((path.drop 3).map event) a3 a10 :=
    .next o3 trace4
  have run3 : Runs base 7 a3 a10 :=
    runNext running3 f3 h3 run4
  have trace2 : Retires base ((path.drop 2).map event) a2 a10 :=
    .next o2 trace3
  have run2 : Runs base 8 a2 a10 :=
    runNext running2 f2 h2 run3
  have trace1 : Retires base ((path.drop 1).map event) a1 a10 :=
    .next o1 trace2
  have run1 : Runs base 9 a1 a10 :=
    runNext running1 f1 h1 run2
  have trace0 : Retires base ((path.drop 0).map event) a0 a10 :=
    .next o0 trace1
  have run0 : Runs base 10 a0 a10 :=
    runNext running0 f0 h0 run1
  have keeps (r : GPR) (keep : r ∉ ([.rax, .rcx, .rdx, .rsp] : List GPR)) : a10.regs.get r = s.regs.get r := by
    calc
      a10.regs.get r = a9.regs.get r := effect_keeps a9 9 r keep
      a9.regs.get r = a8.regs.get r := effect_keeps a8 8 r keep
      a8.regs.get r = a7.regs.get r := effect_keeps a7 7 r keep
      a7.regs.get r = a6.regs.get r := effect_keeps a6 6 r keep
      a6.regs.get r = a5.regs.get r := effect_keeps a5 5 r keep
      a5.regs.get r = a4.regs.get r := effect_keeps a4 4 r keep
      a4.regs.get r = a3.regs.get r := effect_keeps a3 3 r keep
      a3.regs.get r = a2.regs.get r := effect_keeps a2 2 r keep
      a2.regs.get r = a1.regs.get r := effect_keeps a1 1 r keep
      a1.regs.get r = a0.regs.get r := effect_keeps a0 0 r keep
  have frames : ambient a10 = ambient s := by
    calc
      ambient a10 = ambient a9 := (effect_frame a9 9).1
      ambient a9 = ambient a8 := (effect_frame a8 8).1
      ambient a8 = ambient a7 := (effect_frame a7 7).1
      ambient a7 = ambient a6 := (effect_frame a6 6).1
      ambient a6 = ambient a5 := (effect_frame a5 5).1
      ambient a5 = ambient a4 := (effect_frame a4 4).1
      ambient a4 = ambient a3 := (effect_frame a3 3).1
      ambient a3 = ambient a2 := (effect_frame a2 2).1
      ambient a2 = ambient a1 := (effect_frame a1 1).1
      ambient a1 = ambient a0 := (effect_frame a0 0).1
  have bits : a10.oracle.bits = s.oracle.bits := by
    calc
      a10.oracle.bits = a9.oracle.bits := (effect_frame a9 9).2
      a9.oracle.bits = a8.oracle.bits := (effect_frame a8 8).2
      a8.oracle.bits = a7.oracle.bits := (effect_frame a7 7).2
      a7.oracle.bits = a6.oracle.bits := (effect_frame a6 6).2
      a6.oracle.bits = a5.oracle.bits := (effect_frame a5 5).2
      a5.oracle.bits = a4.oracle.bits := (effect_frame a4 4).2
      a4.oracle.bits = a3.oracle.bits := (effect_frame a3 3).2
      a3.oracle.bits = a2.oracle.bits := (effect_frame a2 2).2
      a2.oracle.bits = a1.oracle.bits := (effect_frame a1 1).2
      a1.oracle.bits = a0.oracle.bits := (effect_frame a0 0).2
  have returnStack : a10.regs.rsp = s.regs.rsp + 8 := by
    change a9.regs.rsp + 8 = _
    rw [rsp9]
  have result : a10.regs.rax = referenceStatus s := by
    have flag : a7.flags.zf = (badBits (familyWord s) (portWord s) == 0#64) := by
      change (Value.trunc .q (badBits (familyWord s) (portWord s)) == 0#64) = _
      change (badBits (familyWord s) (portWord s) &&& BitVec.allOnes 64 == 0#64) = _
      rw [BitVec.and_allOnes]
    have copy : a8.regs.rax = (if a7.flags.zf then 0 else 1) := by
      change Value.writeView .b 0 (if a7.flags.zf then 0 else 1) = _
      cases a7.flags.zf <;> rfl
    change Value.writeView .d a8.regs.rax
      (Value.trunc .d (Value.trunc .d a8.regs.rax + Value.trunc .d a8.regs.rax)) = _
    rw [copy, flag, referenceStatus, ← scalar_status]
    by_cases zero : badBits (familyWord s) (portWord s) = 0#64
    · rw [zero]
      rfl
    · have unequal : (badBits (familyWord s) (portWord s) == 0#64) = false :=
        beq_eq_false_iff_ne.mpr zero
      rw [unequal, if_neg zero]
      rfl
  exact ⟨a10, run0, trace0, result, ret, returnStack, running10, mem10, keeps, frames, bits⟩

end Libp2p.CheckAddr.X86_64
