import Requirements.ListOutboundX86_64
import Proofs.ListOutboundX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.ListOutbound.X86_64
open X86
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN ambient)

private theorem codePreserved (base : Val) (s : Cpu) {count extent : Nat}
    (entry : Entry base count extent s) :
    ImageLoaded base (resultMemory s) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  rw [resultMemory, Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j bound hit
  exact entry.separate _ ⟨j, bound, hit⟩
    (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, List.mem_range.mp member, rfl⟩))))

private theorem returnPreserved (base : Val) (s : Cpu) {count extent : Nat}
    (entry : Entry base count extent s) :
    (resultMemory s).readSize .q s.regs.rsp = ReturnWord s := by
  apply may_readN
  intro i bound
  rw [resultMemory, Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j inside hit
  exact entry.separate _ ⟨j, inside, hit⟩
    (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, bound, rfl⟩))))

private theorem observedAt {base : Val} {s t : Cpu} {event : Event} (i : Fin 10)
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


private theorem retiresAppend {base : Val} {s t u : Cpu} {left right : List Event}
    (a : Retires base left s t) (b : Retires base right t u) :
    Retires base (left ++ right) s u := by
  induction a with
  | done => exact b
  | next step tail ih => exact .next step (ih b)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem readsPrefix (base : Val) (s : Cpu) {count extent : Nat}
    (entry : Entry base count extent s) :
    ∃ t, Retires base ((callTrace base s).take 5) s t ∧
      t.rip = base + 23#64 ∧ t.ms = none ∧
      t.regs.rax + 72#64 = flagsAddress s ∧ t.mem = s.mem ∧
      t.regs.rcx = s.regs.rcx ∧ t.regs.rsp = s.regs.rsp := by
  let s0 := s
  let s1 := effect 0 s0
  let s2 := effect 1 s1
  let s3 := effect 2 s2
  let s4 := effect 3 s3
  let s5 := effect 4 s4
  have rax2 : s2.regs.rax = peerNumber s := rfl
  have rax3 : s3.regs.rax = s2.regs.rax * 184#64 := rfl
  have rax4 : s4.regs.rax = s3.regs.rax + tableStart s := rfl
  have rax5 : s5.regs.rax = s4.regs.rax + s.regs.rdx := rfl
  have addr : s5.regs.rax + 72#64 = flagsAddress s := by
    rw [rax5, rax4, rax3, rax2]
    unfold flagsAddress
    ac_rfl
  have pc0 : s0.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : s1.rip = base + 3#64 := by
    change s0.rip + 3#64 = _
    rw [pc0, BitVec.add_assoc]
    rfl
  have pc2 : s2.rip = base + 6#64 := by
    change s1.rip + 3#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have pc3 : s3.rip = base + 13#64 := by
    change s2.rip + 7#64 = _
    rw [pc2, BitVec.add_assoc]
    rfl
  have pc4 : s4.rip = base + 20#64 := by
    change s3.rip + 7#64 = _
    rw [pc3, BitVec.add_assoc]
    rfl
  have pc5 : s5.rip = base + 23#64 := by
    change s4.rip + 3#64 = _
    rw [pc4, BitVec.add_assoc]
    rfl
  have f0 := fetch_site base s0 0 (by decide) entry.loaded pc0
  have h0 : step instructions[0]! s0 = s1 := instruction_effect 0 s0 entry.running (fun bad => False.elim ((by decide : (0 : Nat) ≠ 9) bad))
  have f1 := fetch_site base s1 1 (by decide) entry.loaded pc1
  have h1 : step instructions[1]! s1 = s2 := instruction_effect 1 s1 entry.running (fun bad => False.elim ((by decide : (1 : Nat) ≠ 9) bad))
  have f2 := fetch_site base s2 2 (by decide) entry.loaded pc2
  have h2 : step instructions[2]! s2 = s3 := instruction_effect 2 s2 entry.running (fun bad => False.elim ((by decide : (2 : Nat) ≠ 9) bad))
  have f3 := fetch_site base s3 3 (by decide) entry.loaded pc3
  have h3 : step instructions[3]! s3 = s4 := instruction_effect 3 s3 entry.running (fun bad => False.elim ((by decide : (3 : Nat) ≠ 9) bad))
  have f4 := fetch_site base s4 4 (by decide) entry.loaded pc4
  have h4 : step instructions[4]! s4 = s5 := instruction_effect 4 s4 entry.running (fun bad => False.elim ((by decide : (4 : Nat) ≠ 9) bad))
  have o0 : ObservedStep base s0 s1 (eventAt base s 0) := by
    apply observedAt (s := s0) 0 entry.running f0 h0
    apply Prod.ext pc0
    change [(false, s.regs.rsi + 0#64 + 0#64, 8)] = _
    simp [eventAt]
  have o1 : ObservedStep base s1 s2 (eventAt base s 1) := by
    apply observedAt (s := s1) 1 entry.running f1 h1
    apply Prod.ext pc1
    change [(false, s.regs.rdi + indexWord s * 4 + 0#64, 4)] = _
    simp [eventAt, listCell]
  have o2 : ObservedStep base s2 s3 (eventAt base s 2) := by
    apply observedAt (s := s2) 2 entry.running f2 h2
    apply Prod.ext pc2
    rfl
  have o3 : ObservedStep base s3 s4 (eventAt base s 3) := by
    apply observedAt (s := s3) 3 entry.running f3 h3
    apply Prod.ext pc3
    change [(false, s.regs.rdx + 0#64 + 1328#64, 8)] = _
    simp [eventAt, tableField]
  have o4 : ObservedStep base s4 s5 (eventAt base s 4) := by
    apply observedAt (s := s4) 4 entry.running f4 h4
    apply Prod.ext pc4
    rfl
  exact ⟨s5, .next o0 (.next o1 (.next o2 (.next o3 (.next o4 (.done _))))), pc5, entry.running, addr, rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem writesMiddle (base : Val) (s s5 : Cpu) {count extent : Nat}
    (entry : Entry base count extent s)
    (pc5 : s5.rip = base + 23#64) (live : s5.ms = none)
    (addr : s5.regs.rax + 72#64 = flagsAddress s) (mem5 : s5.mem = s.mem)
    (out5 : s5.regs.rcx = s.regs.rcx) (sp5 : s5.regs.rsp = s.regs.rsp) :
    ∃ t, Retires base (((callTrace base s).drop 5).take 3) s5 t ∧
      t.rip = base + 34#64 ∧ t.ms = none ∧ t.mem = resultMemory s ∧
      t.regs.rsp = s.regs.rsp := by
  let s6 := effect 5 s5
  let s7 := effect 6 s6
  let s8 := effect 7 s7
  have maskValue : s7.regs.rax = resultWord s := by
    change s6.regs.rax &&& 1#64 = _
    change s5.mem.readSize .q (s5.regs.rax + 72#64) &&& 1#64 = _
    rw [addr, mem5]
    change _ &&& outboundMask = _
    rw [mask_outcome]
    rfl
  have mem : s8.mem = resultMemory s := by
    change s5.mem.writeSize .q s5.regs.rcx s7.regs.rax = _
    rw [mem5, out5, maskValue]
    rfl
  have pc6 : s6.rip = base + 27#64 := by
    change s5.rip + 4#64 = _
    rw [pc5, BitVec.add_assoc]
    rfl
  have pc7 : s7.rip = base + 31#64 := by
    change s6.rip + 4#64 = _
    rw [pc6, BitVec.add_assoc]
    rfl
  have pc8 : s8.rip = base + 34#64 := by
    change s7.rip + 3#64 = _
    rw [pc7, BitVec.add_assoc]
    rfl
  have loaded : ImageLoaded base s5.mem := mem5.symm ▸ entry.loaded
  have f5 := fetch_site base s5 5 (by decide) loaded pc5
  have h5 : step instructions[5]! s5 = s6 := instruction_effect 5 s5 live (fun bad => False.elim ((by decide : (5 : Nat) ≠ 9) bad))
  have f6 := fetch_site base s6 6 (by decide) loaded pc6
  have h6 : step instructions[6]! s6 = s7 := instruction_effect 6 s6 live (fun bad => False.elim ((by decide : (6 : Nat) ≠ 9) bad))
  have f7 := fetch_site base s7 7 (by decide) loaded pc7
  have h7 : step instructions[7]! s7 = s8 := instruction_effect 7 s7 live (fun bad => False.elim ((by decide : (7 : Nat) ≠ 9) bad))
  have o5 : ObservedStep base s5 s6 (eventAt base s 5) := by
    apply observedAt (s := s5) 5 live f5 h5
    apply Prod.ext pc5
    change [(false, s5.regs.rax + 0#64 + 72#64, 8)] = _
    simp [eventAt, addr]
  have o6 : ObservedStep base s6 s7 (eventAt base s 6) := by
    apply observedAt (s := s6) 6 live f6 h6
    apply Prod.ext pc6
    rfl
  have o7 : ObservedStep base s7 s8 (eventAt base s 7) := by
    apply observedAt (s := s7) 7 live f7 h7
    apply Prod.ext pc7
    change [(true, s5.regs.rcx + 0#64 + 0#64, 8)] = _
    simp [eventAt, out5]
  exact ⟨s8, .next o5 (.next o6 (.next o7 (.done _))), pc8, live, mem, sp5⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
private theorem returnsTail (base : Val) (s s8 : Cpu) {count extent : Nat}
    (entry : Entry base count extent s)
    (pc8 : s8.rip = base + 34#64) (live : s8.ms = none)
    (mem : s8.mem = resultMemory s) (sp8 : s8.regs.rsp = s.regs.rsp) :
    ∃ t, Retires base ((callTrace base s).drop 8) s8 t ∧
      t.rip = ReturnWord s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0#64 ∧
      t.mem = resultMemory s ∧ t.ms = none := by
  let s9 := effect 8 s8
  let s10 := effect 9 s9
  have loaded : ImageLoaded base s8.mem := by rw [mem]; exact codePreserved base s entry
  have mem9 : s9.mem = s8.mem := rfl
  have sp9 : s9.regs.rsp = s.regs.rsp := sp8
  have ret : s9.mem.readSize .q s9.regs.rsp = ReturnWord s := by
    rw [mem9, sp9, mem]
    exact returnPreserved base s entry
  have pc9 : s9.rip = base + 36#64 := by
    change s8.rip + 2#64 = _
    rw [pc8, BitVec.add_assoc]
    rfl
  have f8 := fetch_site base s8 8 (by decide) loaded pc8
  have h8 : step instructions[8]! s8 = s9 := instruction_effect 8 s8 live (fun bad => False.elim ((by decide : (8 : Nat) ≠ 9) bad))
  have f9 := fetch_site base s9 9 (by decide) (mem9.symm ▸ loaded) pc9
  have h9 : step instructions[9]! s9 = s10 := instruction_effect 9 s9 live (fun _ => ret.symm ▸ entry.returnCanonical)
  have o8 : ObservedStep base s8 s9 (eventAt base s 8) := by
    apply observedAt (s := s8) 8 live f8 h8
    apply Prod.ext pc8
    rfl
  have o9 : ObservedStep base s9 s10 (eventAt base s 9) := by
    apply observedAt (s := s9) 9 live f9 h9
    apply Prod.ext pc9
    change [(false, s9.regs.rsp, 8)] = _
    rw [sp9]
    rfl
  exact ⟨s10, .next o8 (.next o9 (.done _)), ret, congrArg (· + 8#64) sp9, rfl, mem, live⟩

theorem executes (base : Val) (s : Cpu) {count extent : Nat}
    (entry : Entry base count extent s) :
    ∃ t, Retires base (callTrace base s) s t ∧ Runs base 10 s t ∧
      t.rip = ReturnWord s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rax = 0#64 ∧
      t.mem = resultMemory s ∧ t.ms = none := by
  obtain ⟨p, hp, pc5, live5, addr, mem5, out5, sp5⟩ := readsPrefix base s entry
  obtain ⟨q, hq, pc8, live8, mem8, sp8⟩ := writesMiddle base s p entry pc5 live5 addr mem5 out5 sp5
  obtain ⟨t, ht, ret, sp, status, mem, live⟩ := returnsTail base s q entry pc8 live8 mem8 sp8
  have run : Retires base (callTrace base s) s t := retiresAppend hp (retiresAppend hq ht)
  exact ⟨t, run, runsOfRetires run, ret, sp, status, mem, live⟩

def Kept (s t : Cpu) : Prop :=
  (∀ r : GPR, r ≠ .rax → r ≠ .rsi → r ≠ .rsp → t.regs.get r = s.regs.get r) ∧
    ambient t = ambient s ∧ t.oracle.bits = s.oracle.bits ∧ t.flags.df = s.flags.df

private theorem stepKeeps (i : Fin 10) (s : Cpu) (running : s.ms = none) :
    Kept s (step instructions[i.val] s) := by
  by_cases last : i.val = 9
  · have idx : i = 9 := Fin.ext last
    subst i
    change Kept s (step ⟨.ret, 1⟩ s)
    by_cases good : canonical (s.mem.readSize .q s.regs.rsp) = true
    · rw [Libp2p.ShellSize.X86_64.return_step s running good]
      refine ⟨?_, rfl, rfl, rfl⟩
      intro r ha hi hp
      cases r <;> simp_all [Cpu.setReg, Cpu.setRip, Regs.get, Regs.set]
    · have halted : step ⟨.ret, 1⟩ s =
          s.halt (.unimplemented "non-canonical return address (#GP(0) in hardware)") := by
        simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readMem, Regs.get, good]
      rw [halted]
      simp only [Cpu.halt, running]
      exact ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
  · rw [instruction_effect i s running (fun h => False.elim (last h))]
    obtain ⟨i, bound⟩ := i
    change i ≠ 9 at last
    have choices : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases choices with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, rfl, rfl, rfl⟩ <;> intro r ha hi hp <;> cases r <;>
      simp_all [effect, add, mask, advance, ShellSize.X86_64.multiplied,
        Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get, Regs.set]

theorem kept_of_retires {base : Val} {s t : Cpu} {events : List Event}
    (run : Retires base events s t) : Kept s t := by
  induction run with
  | done => exact ⟨fun _ _ _ _ => rfl, rfl, rfl, rfl⟩
  | next one tail ih =>
    cases one with
    | exec index running fetched =>
      obtain ⟨regs, env, bits, direction⟩ := stepKeeps index _ running
      exact ⟨fun r a b c => (ih.1 r a b c).trans (regs r a b c),
        ih.2.1.trans env, ih.2.2.1.trans bits, ih.2.2.2.trans direction⟩

end Libp2p.ListOutbound.X86_64
