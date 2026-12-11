import Requirements.McArgsX86_64
import Proofs.McArgsX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.McArgs.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

theorem store_frame (s : Cpu) (m : Mem) (out : Fin 4) (a : Val)
    (apart : ¬OutputByte s a) : (storeOutput s m out).read a = m.read a := by
  unfold storeOutput Mem.writeSize
  rw [Size.bytes, writeN_outside _ _ _ _ 8]
  intro i bound hit
  exact apart ⟨out, i, bound, hit⟩

private theorem code_kept {base : Val} {s : Cpu} (entry : Entry base s)
    (m : Mem) (out : Fin 4) (loaded : ImageLoaded base m) : ImageLoaded base (storeOutput s m out) := by
  unfold ImageLoaded memoryImage at *
  rw [← loaded]
  apply List.map_congr_left
  intro i member
  rw [store_frame]
  intro hit
  exact entry.separate _ hit (.inr (.inl ⟨i, List.mem_range.mp member, rfl⟩))

private theorem read_kept (s : Cpu) (m : Mem) (out : Fin 4) (address : Val)
    (apart : ∀ a, Span address 8 a → ¬OutputByte s a) :
    (storeOutput s m out).readSize .q address = m.readSize .q address := by
  apply may_readN
  intro i bound
  exact store_frame _ _ _ _ (apart _ ⟨i, bound, rfl⟩)

private theorem state_apart {base : Val} {s : Cpu} (entry : Entry base s) {off : Nat}
    (fits : off + 8 ≤ stateBytes s) :
    ∀ a, Span (s.regs.rdi + BitVec.ofNat 64 off) 8 a → ¬OutputByte s a := by
  rintro a ⟨j, bound, rfl⟩ output
  exact entry.separate _ output (.inl ⟨off + j, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩)

private theorem stack_apart {base : Val} {s : Cpu} (entry : Entry base s) :
    ∀ a, Span s.regs.rsp 8 a → ¬OutputByte s a :=
  fun _ span output => entry.separate _ output (.inr (.inr span))

private theorem result_index (s : Cpu) : resultWord s 0 = s.mem.readSize .q (indexAddress s) := by
  simp [resultWord, description, describe]

private theorem result_slots (s : Cpu) : resultWord s 1 = s.mem.readSize .q (countAddress s) <<< (1 : Nat) :=
  (shift_slots _).symm

private theorem result_entries (s : Cpu) : resultWord s 2 = s.mem.readSize .q (entriesAddress s) := by
  simp [resultWord, description, describe]

private theorem observedAt {base : Val} {s t : Cpu} {event : Event} (i : Fin 11)
    (running : s.ms = none) (fetched : fetch base s = some instructions[i.val]!)
    (effect : step instructions[i.val]! s = t)
    (obs : observation s instructions[i.val]! = event) :
    ObservedStep base s t event := by
  rw [← effect, ← obs]
  have fit : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val fit] at fetched ⊢
  exact .exec ⟨i, fit⟩ running fetched

private theorem runsOfRetires {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) : Runs base events.length s t := by
  induction run with
  | done => exact .refl _
  | next one tail ih =>
    cases one with
    | exec index running fetched => exact .step running fetched ih



set_option linter.unusedSimpArgs false in
theorem observation_site (base : Val) (s : Cpu) (i : Fin 11)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val]!) :
    observation s instructions[i.val]! = eventAt base s i.val := by
  obtain ⟨i, bound⟩ := i
  have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
      i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
  rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [observation, instructions, sites, YamuxHeader.X86_64.candidateDataAccess,
      YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset, Regs.get, eventAt, pc,
      indexAddress, entriesAddress, countAddress, strideAddress, output]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem executes (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ t, Retires base (callTrace base s) s t ∧ Runs base 11 s t ∧
      t.rip = ReturnWord s ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.regs.rax = 0#64 ∧ t.mem = resultMemory s ∧ t.ms = none := by
  let s0 := s
  let m1 := storeOutput s s.mem 0
  let m2 := storeOutput s m1 1
  let m3 := storeOutput s m2 2
  let m4 := resultMemory s
  let s1 := advance (s0.setReg .q .rax (resultWord s 0)) 7
  let s2 := advance {s1 with mem := m1} 3
  let s3 := advance (s2.setReg .q .rax (s.mem.readSize .q (countAddress s))) 7
  let s4 := effect 3 s3
  let s5 := advance {s4 with mem := m2} 3
  let s6 := advance (s5.setReg .q .rax (resultWord s 2)) 7
  let s7 := advance {s6 with mem := m3} 3
  let s8 := advance (s7.setReg .q .rax (resultWord s 3)) 7
  let s9 := advance {s8 with mem := m4} 3
  let s10 := effect 9 s9
  let s11 := (s10.setReg .q .rsp (s.regs.rsp + 8)).setRip (ReturnWord s)
  have image0 := entry.loaded
  have image1 := code_kept entry s.mem 0 image0
  have image2 := code_kept entry m1 1 image1
  have image3 := code_kept entry m2 2 image2
  have image4 := code_kept entry m3 3 image3
  have pc0 : s0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : s1.rip = base + 7#64 := by
    change s0.rip + 7#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : s2.rip = base + 10#64 := by
    change s1.rip + 3#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : s3.rip = base + 17#64 := by
    change s2.rip + 7#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : s4.rip = base + 20#64 := by
    change s3.rip + 3#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : s5.rip = base + 23#64 := by
    change s4.rip + 3#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have pc6 : s6.rip = base + 30#64 := by
    change s5.rip + 7#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : s7.rip = base + 33#64 := by
    change s6.rip + 3#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : s8.rip = base + 40#64 := by
    change s7.rip + 7#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have pc9 : s9.rip = base + 43#64 := by
    change s8.rip + 3#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl

  have pc10 : s10.rip = base + 45#64 := by
    change s9.rip + 2#64 = _
    rw [pc9, BitVec.add_assoc]
    rfl

  have keptCount : m1.readSize .q (countAddress s) = s.mem.readSize .q (countAddress s) :=
    read_kept s s.mem 0 _ (state_apart entry (off := 1400) (fieldsFit entry.layout).2.1)
  have apartEntries := state_apart entry (off := 1392) (fieldsFit entry.layout).1
  have keptEntries : m2.readSize .q (entriesAddress s) = s.mem.readSize .q (entriesAddress s) :=
    (read_kept s m1 1 _ apartEntries).trans (read_kept s s.mem 0 _ apartEntries)
  have apartStride := state_apart entry (off := 1416) (strideFits entry.layout)
  have keptStride : m3.readSize .q (strideAddress s) = s.mem.readSize .q (strideAddress s) :=
    (read_kept s m2 2 _ apartStride).trans
      ((read_kept s m1 1 _ apartStride).trans (read_kept s s.mem 0 _ apartStride))
  have keptReturn : ReturnWord s10 = ReturnWord s := by
    change m4.readSize .q s.regs.rsp = _
    unfold m4 resultMemory
    rw [read_kept _ _ _ _ (stack_apart entry), read_kept _ _ _ _ (stack_apart entry),
      read_kept _ _ _ _ (stack_apart entry), read_kept _ _ _ _ (stack_apart entry)]
    rfl
  have e0 : step instructions[0]! s0 = s1 := by
    rw [show instructions[0]! = instructions[(0 : Fin 11).val] from rfl, instruction_effect (0 : Fin 11) s0 entry.running]
    · unfold s1
      rw [result_index]
      rfl
    · intro h
      contradiction
  have e1 : step instructions[1]! s1 = s2 := by
    rw [show instructions[1]! = instructions[(1 : Fin 11).val] from rfl, instruction_effect (1 : Fin 11) s1 entry.running]
    · rfl
    · intro h
      contradiction
  have e2 : step instructions[2]! s2 = s3 := by
    rw [show instructions[2]! = instructions[(2 : Fin 11).val] from rfl, instruction_effect (2 : Fin 11) s2 entry.running]
    · change advance (s2.setReg .q .rax (m1.readSize .q (countAddress s))) 7 = _
      rw [keptCount]
    · intro h
      contradiction
  have e3 : step instructions[3]! s3 = s4 := by
    rw [show instructions[3]! = instructions[(3 : Fin 11).val] from rfl, instruction_effect (3 : Fin 11) s3 entry.running]
    intro h
    contradiction
  have e4 : step instructions[4]! s4 = s5 := by
    rw [show instructions[4]! = instructions[(4 : Fin 11).val] from rfl, instruction_effect (4 : Fin 11) s4 entry.running]
    · change advance {s4 with mem := m1.writeSize .q (output s 1) (s.mem.readSize .q (countAddress s) <<< (1 : Nat))} 3 = _
      rw [← result_slots]
      rfl
    · intro h
      contradiction
  have e5 : step instructions[5]! s5 = s6 := by
    rw [show instructions[5]! = instructions[(5 : Fin 11).val] from rfl, instruction_effect (5 : Fin 11) s5 entry.running]
    · change advance (s5.setReg .q .rax (m2.readSize .q (entriesAddress s))) 7 = _
      rw [keptEntries, ← result_entries]
    · intro h
      contradiction
  have e6 : step instructions[6]! s6 = s7 := by
    rw [show instructions[6]! = instructions[(6 : Fin 11).val] from rfl, instruction_effect (6 : Fin 11) s6 entry.running]
    · rfl
    · intro h
      contradiction
  have e7 : step instructions[7]! s7 = s8 := by
    rw [show instructions[7]! = instructions[(7 : Fin 11).val] from rfl, instruction_effect (7 : Fin 11) s7 entry.running]
    · change advance (s7.setReg .q .rax (m3.readSize .q (strideAddress s))) 7 = _
      rw [keptStride]
      simp [s8, resultWord, description, describe]
    · intro h
      contradiction
  have e8 : step instructions[8]! s8 = s9 := by
    rw [show instructions[8]! = instructions[(8 : Fin 11).val] from rfl, instruction_effect (8 : Fin 11) s8 entry.running]
    · rfl
    · intro h
      contradiction
  have e9 : step instructions[9]! s9 = s10 := by
    rw [show instructions[9]! = instructions[(9 : Fin 11).val] from rfl, instruction_effect (9 : Fin 11) s9 entry.running]
    intro h
    contradiction
  have e10 : step instructions[10]! s10 = s11 := by
    rw [show instructions[10]! = instructions[(10 : Fin 11).val] from rfl, instruction_effect (10 : Fin 11) s10 entry.running]
    · change (s10.setReg .q .rsp (s.regs.rsp + 8)).setRip (ReturnWord s10) = _
      rw [keptReturn]
    · intro _
      rw [keptReturn]
      exact entry.returnCanonical
  have run : Retires base (callTrace base s) s s11 := by
    unfold callTrace
    refine .next (observedAt 0 (s := s0) entry.running (fetch_site base s0 0 (by decide) image0 pc0) e0 ?_) ?_
    · rw [observation_site base s0 0 pc0]
      rfl
    refine .next (observedAt 1 (s := s1) entry.running (fetch_site base s1 1 (by decide) image0 pc1) e1 ?_) ?_
    · rw [observation_site base s1 1 pc1]
      rfl
    refine .next (observedAt 2 (s := s2) entry.running (fetch_site base s2 2 (by decide) image1 pc2) e2 ?_) ?_
    · rw [observation_site base s2 2 pc2]
      rfl
    refine .next (observedAt 3 (s := s3) entry.running (fetch_site base s3 3 (by decide) image1 pc3) e3 ?_) ?_
    · rw [observation_site base s3 3 pc3]
      rfl
    refine .next (observedAt 4 (s := s4) entry.running (fetch_site base s4 4 (by decide) image1 pc4) e4 ?_) ?_
    · rw [observation_site base s4 4 pc4]
      rfl
    refine .next (observedAt 5 (s := s5) entry.running (fetch_site base s5 5 (by decide) image2 pc5) e5 ?_) ?_
    · rw [observation_site base s5 5 pc5]
      rfl
    refine .next (observedAt 6 (s := s6) entry.running (fetch_site base s6 6 (by decide) image2 pc6) e6 ?_) ?_
    · rw [observation_site base s6 6 pc6]
      rfl
    refine .next (observedAt 7 (s := s7) entry.running (fetch_site base s7 7 (by decide) image3 pc7) e7 ?_) ?_
    · rw [observation_site base s7 7 pc7]
      rfl
    refine .next (observedAt 8 (s := s8) entry.running (fetch_site base s8 8 (by decide) image3 pc8) e8 ?_) ?_
    · rw [observation_site base s8 8 pc8]
      rfl
    refine .next (observedAt 9 (s := s9) entry.running (fetch_site base s9 9 (by decide) image4 pc9) e9 ?_) ?_
    · rw [observation_site base s9 9 pc9]
      rfl
    refine .next (observedAt 10 (s := s10) entry.running (fetch_site base s10 10 (by decide) image4 pc10) e10 ?_) ?_
    · rw [observation_site base s10 10 pc10]
      rfl
    exact .done _
  exact ⟨s11, run, runsOfRetires run, rfl, rfl, rfl, rfl, entry.running⟩

def Kept (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rsp → t.regs.get r = s.regs.get r) ∧
    ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits ∧ t.flags.df = s.flags.df

private theorem stepKeeps (i : Fin 11) (s : Cpu) (running : s.ms = none) :
    Kept s (step instructions[i.val] s) := by
  by_cases last : i.val = 10
  · have idx : i = 10 := Fin.ext last
    subst i
    change Kept s (step ⟨.ret, 1⟩ s)
    by_cases good : canonical (s.mem.readSize .q s.regs.rsp) = true
    · rw [Libp2p.ShellSize.X86_64.return_step s running good]
      refine ⟨?_, rfl, rfl, rfl⟩
      intro r ha hp
      cases r <;> simp_all [Cpu.setReg, Cpu.setRip, Regs.get, Regs.set]
    · have halted : step ⟨.ret, 1⟩ s =
          s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)") := by
        simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Regs.get, good]
      rw [halted]
      simp only [Cpu.halt, running]
      exact ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩
  · rw [instruction_effect i s running (fun h => False.elim (last h))]
    obtain ⟨i, bound⟩ := i
    change i ≠ 10 at last
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, rfl, rfl, rfl⟩ <;> intro r ha hp <;> cases r <;>
      simp_all [effect, store, advance,
        Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set]

theorem kept_of_retires {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) : Kept s t := by
  induction run with
  | done => exact ⟨fun _ _ _ => rfl, rfl, rfl, rfl⟩
  | next one tail ih =>
    cases one with
    | exec index running fetched =>
      obtain ⟨regs, env, bits, direction⟩ := stepKeeps index _ running
      exact ⟨fun r a b => (ih.1 r a b).trans (regs r a b),
        ih.2.1.trans env, ih.2.2.1.trans bits, ih.2.2.2.trans direction⟩

end Libp2p.McArgs.X86_64
