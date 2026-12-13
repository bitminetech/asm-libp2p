import Requirements.BehaviourPenaltyX86_64
import Proofs.BehaviourPenaltyX86_64Steps
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.BehaviourPenalty.X86_64

open X86
open Libp2p.ShellSize.X86_64 (testZero test_zero mov_load mov_reg conditional_branch checked_branch
  zero_reg32 return_step)
open Libp2p.VarintLength.X86_64 (writeN_outside may_readN)

set_option maxRecDepth 100000
set_option maxHeartbeats 3200000

private theorem writeLeavesImage (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdi v) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.codeSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem writeLeavesReturn (base : Val) (s : Cpu) (entry : Entry base s) (v : Val) :
    (s.mem.writeSize .q s.regs.rdi v).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact entry.outputSeparate ⟨j, jInside⟩ ⟨i, inside⟩ hit.symm

private theorem traceStep {base : Val} {s t : Cpu} {event : Event}
    (i : Fin 16) (running : s.ms = none) (loaded : ImageLoaded base s.mem)
    (pc : s.rip = base + BitVec.ofNat 64 offsets[i.val])
    (observation : X86_64.observation s instructions[i.val] = event)
    (effect : step instructions[i.val] s = t) :
    ObservedStep base s t event := by
  rw [← observation, ← effect]
  have fetched := fetch_site base s i.val i.isLt loaded pc
  have bound : i.val < instructions.length := i.isLt
  rw [getElem!_pos instructions i.val bound] at fetched
  exact .exec i running fetched

private theorem append_retires {base : Val} {s t u : Cpu} {head tail : List Event}
    (a : Retires base head s t) (b : Retires base tail t u) :
    Retires base (head ++ tail) s u := by
  induction a with
  | done => exact b
  | next one _ ih => exact .next one (ih b)

private theorem maskedAccrued (s : Cpu) (raised : BitVec 32) (masked : Masked s) :
    Masked {s with mxcsr := s.mxcsr ||| raised} := by
  unfold Masked at *
  dsimp only
  rw [BitVec.ushiftRight_or_distrib, BitVec.and_or_distrib_right, masked]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases (0x3f#32).getLsbD i <;> simp

private theorem loadCount (s : Cpu) (running : s.ms = none) :
    step instructions[0] s = (s.setReg .q .rax (inputWord s)).setRip (s.rip + 3) := by
  change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi}), 3⟩ s = _
  rw [mov_load _ _ _ _ _ running]
  simp [inputWord, Regs.get]

def highHalf (s : Cpu) : Cpu := jamLowBit (shiftHalf (keepLowBit
  ((s.setReg .q .rcx s.regs.rax).setRip (s.rip + 3))))

def branch (s : Cpu) (count : Val) : Cpu :=
  s.setRip (s.rip + if count.msb then 9 else 2)

def converted (s : Cpu) (count : Val) : Cpu :=
  if count.msb then add (convertCount (highHalf s)) .x1 .x1
  else
    let low := convertCount s
    low.setRip (low.rip + 23)

theorem branchEntry (base : Val) (s : Cpu) (entry : Entry base s) :
    let count := inputWord s
    let a := (s.setReg .q .rax count).setRip (s.rip + 3)
    let b := testZero a .rax 3
    let t := branch b count
    Retires base ([0, 1, 2].map (eventAt base s.regs.rsi s.regs.rdi s.regs.rsp)) s t ∧
      t.rip = (if count.msb then base + 15 else base + 8) ∧
      t.regs.rax = count ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.mxcsr = s.mxcsr ∧ t.regs.rcx = s.regs.rcx ∧ t.regs.rdi = s.regs.rdi ∧
      t.regs.rsi = s.regs.rsi ∧ t.regs.rsp = s.regs.rsp := by
  let count := inputWord s
  let a := (s.setReg .q .rax count).setRip (s.rip + 3)
  let b := testZero a .rax 3
  let t := branch b count
  have pc0 : s.rip = base + 0#64 := by simpa using entry.pc
  have pc1 : a.rip = base + 3#64 := by change s.rip + 3#64 = _; rw [entry.pc]
  have pc2 : b.rip = base + 6#64 := by
    change a.rip + 3#64 = _
    rw [pc1, BitVec.add_assoc]
    rfl
  have countReg : a.regs.rax = count := by simp [a, Cpu.setReg, Regs.set, Cpu.setRip]
  have runningA : a.ms = none := entry.running
  have runningB : b.ms = none := entry.running
  have advance : b.rip + 2#64 + 7#64 = b.rip + 9#64 := by rw [BitVec.add_assoc]; rfl
  have takenDest : b.rip + 9#64 = base + 15#64 := by rw [pc2, BitVec.add_assoc]; rfl
  have valid : canonical (b.rip + 9#64) = true := by
    rw [takenDest]
    exact entry.codeCanonical 15 (by decide +kernel)
  have stepB : step instructions[2] b = t := by
    change step ⟨.jcc .s 7, 2⟩ b = _
    rw [conditional_branch _ _ _ _ runningB]
    change (if Cc.eval .s b.flags then b.setRipChecked (b.rip + 2#64 + 7#64)
      else b.setRip (b.rip + 2#64)) = t
    rw [advance, checked_branch _ _ valid]
    have sign := test_sign a
    change Cc.eval .s b.flags = a.regs.rax.msb at sign
    rw [sign, countReg]
    cases choice : count.msb <;> simp [t, branch, choice]
  have completed : Retires base ([0, 1, 2].map (eventAt base s.regs.rsi s.regs.rdi s.regs.rsp)) s t := by
    refine .next (traceStep 0 entry.running entry.loaded pc0 ?_ (loadCount s entry.running)) ?_
    · change (s.rip, [(false, (Ea.addr {base := some .rsi} s (s.rip + 3)), 8)]) = _
      simp [Ea.addr, Ea.offset, Regs.get, eventAt, offsets, pc0]
    refine .next (traceStep (s := a) 1 runningA entry.loaded pc1 ?_ (test_zero a .rax 3 runningA)) ?_
    · change (a.rip, []) = _
      rw [pc1]
      rfl
    refine .next (traceStep (s := b) 2 runningB entry.loaded pc2 ?_ stepB) (.done _)
    change (b.rip, []) = _
    rw [pc2]
    rfl
  refine ⟨completed, ?_, countReg, rfl, entry.running, rfl, rfl, rfl, rfl, rfl⟩
  unfold branch
  change b.rip + (if count.msb then 9 else 2) = _
  cases count.msb <;> rw [pc2, BitVec.add_assoc] <;> rfl

private theorem incrementPath (base : Val) (s : Cpu) (count : Val)
    (atBranch : s.rip = (if count.msb then base + 15 else base + 8))
    (running : s.ms = none) (loaded : ImageLoaded base s.mem) (masked : Masked s)
    (canonicalJoin : canonical (base + 36#64) = true) :
    let next := converted s count
    let cases := if count.msb then [5, 6, 7, 8, 9, 10] else [3, 4]
    Retires base (cases.map (eventAt base s.regs.rsi s.regs.rdi s.regs.rsp)) s next ∧
      next.rip = base + 36#64 ∧ next.ms = none ∧ next.mem = s.mem ∧ Masked next ∧
      next.regs.rsi = s.regs.rsi ∧ next.regs.rdi = s.regs.rdi ∧ next.regs.rsp = s.regs.rsp := by
  by_cases high : count.msb = true
  · simp only [high, if_true, converted] at atBranch ⊢
    let s1 := (s.setReg .q .rcx s.regs.rax).setRip (s.rip + 3)
    let s2 := keepLowBit s1
    let s3 := shiftHalf s2
    let s4 := jamLowBit s3
    let s5 := convertCount s4
    let s6 := add s5 .x1 .x1
    have pc0 : s.rip = base + 15#64 := atBranch
    have pc1 : s1.rip = base + 18#64 := by change s.rip + 3#64 = _; rw [pc0, BitVec.add_assoc]; rfl
    have pc2 : s2.rip = base + 21#64 := by change s1.rip + 3#64 = _; rw [pc1, BitVec.add_assoc]; rfl
    have pc3 : s3.rip = base + 24#64 := by change s2.rip + 3#64 = _; rw [pc2, BitVec.add_assoc]; rfl
    have pc4 : s4.rip = base + 27#64 := by change s3.rip + 3#64 = _; rw [pc3, BitVec.add_assoc]; rfl
    have pc5 : s5.rip = base + 32#64 := by change s4.rip + 5#64 = _; rw [pc4, BitVec.add_assoc]; rfl
    have pc6 : s6.rip = base + 36#64 := by change s5.rip + 4#64 = _; rw [pc5, BitVec.add_assoc]; rfl
    have e0 : step instructions[5] s = s1 := mov_reg s .rcx .rax 3 running
    have e1 : step instructions[6] s1 = s2 := keepLowBit_step s1 running
    have e2 : step instructions[7] s2 = s3 := shiftHalf_step s2 running
    have e3 : step instructions[8] s3 = s4 := jamLowBit_step s3 running
    have m4 : Masked s4 := masked
    have e4 : step instructions[9] s4 = s5 := convert_step s4 running m4
    have m5 : Masked s5 := maskedAccrued s4 _ m4
    have e5 : step instructions[10] s5 = s6 := add_step s5 .x1 .x1 running m5
    have m6 : Masked s6 := maskedAccrued s5 _ m5
    refine ⟨?_, pc6, running, rfl, m6, rfl, rfl, rfl⟩
    refine .next (traceStep 5 running loaded pc0 ?_ e0) ?_
    · change (s.rip, []) = _; rw [pc0]; rfl
    refine .next (traceStep (s := s1) 6 running loaded pc1 ?_ e1) ?_
    · change (s1.rip, []) = _; rw [pc1]; rfl
    refine .next (traceStep (s := s2) 7 running loaded pc2 ?_ e2) ?_
    · change (s2.rip, []) = _; rw [pc2]; rfl
    refine .next (traceStep (s := s3) 8 running loaded pc3 ?_ e3) ?_
    · change (s3.rip, []) = _; rw [pc3]; rfl
    refine .next (traceStep (s := s4) 9 running loaded pc4 ?_ e4) ?_
    · change (s4.rip, []) = _; rw [pc4]; rfl
    refine .next (traceStep (s := s5) 10 running loaded pc5 ?_ e5) (.done _)
    change (s5.rip, []) = _
    rw [pc5]
    rfl
  · simp only [high, converted] at atBranch ⊢
    let s1 := convertCount s
    let s2 := s1.setRip (s1.rip + 23#64)
    have pc0 : s.rip = base + 8#64 := atBranch
    have pc1 : s1.rip = base + 13#64 := by change s.rip + 5#64 = _; rw [pc0, BitVec.add_assoc]; rfl
    have pc2 : s2.rip = base + 36#64 := by change s1.rip + 23#64 = _; rw [pc1, BitVec.add_assoc]; rfl
    have canonicalJump : canonical (s1.rip + 23#64) = true := by
      change canonical s2.rip = true
      rw [pc2]
      exact canonicalJoin
    have e0 : step instructions[3] s = s1 := convert_step s running masked
    have e1 : step instructions[4] s1 = s2 := jump_step s1 running canonicalJump
    have m2 : Masked s2 := maskedAccrued s _ masked
    refine ⟨?_, pc2, running, rfl, m2, rfl, rfl, rfl⟩
    refine .next (traceStep 3 running loaded pc0 ?_ e0) ?_
    · change (s.rip, []) = _; rw [pc0]; rfl
    refine .next (traceStep (s := s1) 4 running loaded pc1 ?_ e1) (.done _)
    change (s1.rip, []) = _
    rw [pc1]
    rfl

def computed (s : Cpu) : Cpu :=
  let loaded := (s.setXmm .x0 ((counterWord s).setWidth 128)).setRip (s.rip + 4)
  add loaded .x0 .x1

private theorem finishPath (base : Val) (initial s : Cpu) (entry : Entry base initial)
    (running : s.ms = none) (masked : Masked s)
    (pc : s.rip = base + 36#64) (memEq : s.mem = initial.mem)
    (_inputEq : s.regs.rsi = initial.regs.rsi)
    (outputEq : s.regs.rdi = initial.regs.rdi) (stackEq : s.regs.rsp = initial.regs.rsp) :
    ∃ out, Retires base ([11, 12, 13, 14, 15].map
        (eventAt base initial.regs.rsi initial.regs.rdi initial.regs.rsp)) s out ∧
      out.mem = initial.mem.writeSize .q initial.regs.rdi (((computed s).getXmm .x0).setWidth 64) ∧
      out.regs.rax = 0 ∧ out.regs.rsp = initial.regs.rsp + 8 ∧ out.mxcsr = (computed s).mxcsr ∧
      out.ms = none ∧ out.rip = initial.mem.readSize .q initial.regs.rsp ∧ Preserved s out := by
  let s1 := (s.setXmm .x0 ((counterWord s).setWidth 128)).setRip (s.rip + 4)
  let s2 := computed s
  let value := ((computed s).getXmm .x0).setWidth 64
  let s3 := ({s2 with mem := initial.mem.writeSize .q initial.regs.rdi value} : Cpu).setRip (s2.rip + 4)
  let s4 := ((s3.undefBit.2.setFlags (Flags.logic .d 0 s3.undefBit.1 s3.flags)).setReg .d .rax 0)
    |>.setRip (s3.rip + 2)
  let caller := initial.mem.readSize .q initial.regs.rsp
  let out := (s4.setReg .q .rsp (s4.regs.rsp + 8)).setRip caller
  have e0 : step instructions[11] s = s1 := load_counter s running
  have e1 : step instructions[12] s1 = s2 := add_step s1 .x0 .x1 running masked
  have e2 : step instructions[13] s2 = s3 := by
    rw [store_counter s2 running]
    change ({s2 with mem := s.mem.writeSize .q s.regs.rdi value} : Cpu).setRip (s2.rip + 4) = _
    rw [memEq, outputEq]
  have e3 : step instructions[14] s3 = s4 := zero_reg32 s3 .rax 2 running
  have retWord : s4.mem.readSize .q s4.regs.rsp = caller := by
    change (initial.mem.writeSize .q initial.regs.rdi value).readSize .q s.regs.rsp = _
    rw [stackEq]
    exact writeLeavesReturn base initial entry value
  have retCanonical : canonical (s4.mem.readSize .q s4.regs.rsp) = true := by
    rw [retWord]
    exact entry.returnCanonical
  have e4 : step instructions[15] s4 = out := by
    change step ⟨.ret, 1⟩ s4 = _
    rw [return_step s4 running retCanonical]
    change (s4.setReg .q .rsp (s4.regs.rsp + 8)).setRip (s4.mem.readSize .q s4.regs.rsp) = _
    rw [retWord]
  have pc1 : s1.rip = base + 40#64 := by change s.rip + 4#64 = _; rw [pc, BitVec.add_assoc]; rfl
  have pc2 : s2.rip = base + 44#64 := by change s1.rip + 4#64 = _; rw [pc1, BitVec.add_assoc]; rfl
  have pc3 : s3.rip = base + 48#64 := by change s2.rip + 4#64 = _; rw [pc2, BitVec.add_assoc]; rfl
  have pc4 : s4.rip = base + 50#64 := by change s3.rip + 2#64 = _; rw [pc3, BitVec.add_assoc]; rfl
  have before : ImageLoaded base s.mem := by rw [memEq]; exact entry.loaded
  have after := writeLeavesImage base initial entry value
  refine ⟨out, ?_, rfl, rfl, ?_, rfl, running, rfl, ?_⟩
  · refine .next (traceStep 11 running before pc ?_ e0) ?_
    · change (s.rip, [(false, Ea.addr {base := some .rdi} s (s.rip + 4), 8)]) = _
      simp [Ea.addr, Ea.offset, Regs.get, eventAt, offsets, pc, outputEq]
    refine .next (traceStep (s := s1) 12 running before pc1 ?_ e1) ?_
    · change (s1.rip, []) = _; rw [pc1]; rfl
    refine .next (traceStep (s := s2) 13 running before pc2 ?_ e2) ?_
    · change (s2.rip, [(true, Ea.addr {base := some .rdi} s2 (s2.rip + 4), 8)]) = _
      have same : s2.regs.rdi = initial.regs.rdi := outputEq
      simp [Ea.addr, Ea.offset, Regs.get, eventAt, offsets, pc2, same]
    refine .next (traceStep (s := s3) 14 running after pc3 ?_ e3) ?_
    · change (s3.rip, []) = _; rw [pc3]; rfl
    refine .next (traceStep (s := s4) 15 running after pc4 ?_ e4) (.done _)
    change (s4.rip, [(false, s.regs.rsp, 8)]) = _
    rw [pc4, stackEq]
    rfl
  · have spBefore : s4.regs.rsp = initial.regs.rsp := stackEq
    change (s4.setReg .q .rsp (s4.regs.rsp + 8)).regs.rsp = _
    simp [Cpu.setReg, Regs.set, spBefore]

  · refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
    · intro r kept
      cases r <;> first | rfl | simp_all
    · intro r not0 not1
      cases r <;> first | contradiction | rfl

private theorem conversionPreserved (s : Cpu) (count : Val) :
    Preserved s (converted (branch (testZero ((s.setReg .q .rax count).setRip (s.rip + 3)) .rax 3) count) count) := by
  cases high : count.msb <;> simp only [converted, high, if_true] <;>
    refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  all_goals
    intro r
    cases r <;> first | (intro h; contradiction) | (intro h k; contradiction) | (intros; rfl) | simp_all

theorem retiresComplete (base : Val) (s : Cpu) (entry : Entry base s) :
    let count := inputWord s
    let afterBranch := branch (testZero ((s.setReg .q .rax count).setRip (s.rip + 3)) .rax 3) count
    let effect := computed (converted afterBranch count)
    ∃ out, Retires base (callTrace base s) s out ∧
      out.mem = s.mem.writeSize .q s.regs.rdi ((effect.getXmm .x0).setWidth 64) ∧
      out.regs.rax = 0 ∧ out.regs.rsp = s.regs.rsp + 8 ∧
      out.rip = s.mem.readSize .q s.regs.rsp ∧ out.ms = none ∧ out.mxcsr = effect.mxcsr ∧ Preserved s out := by
  dsimp only
  obtain ⟨initial, atBranch, countKnown, memory, running, mx, rcx, output, input, stack⟩ :=
    branchEntry base s entry
  let count := inputWord s
  let afterBranch := branch (testZero ((s.setReg .q .rax count).setRip (s.rip + 3)) .rax 3) count
  have loaded : ImageLoaded base afterBranch.mem := by rw [memory]; exact entry.loaded
  have masked : Masked afterBranch := by change (afterBranch.mxcsr >>> 7) &&& 0x3f = _; rw [mx]; exact entry.masked
  have join : canonical (base + 36#64) = true := entry.codeCanonical 36 (by decide +kernel)
  obtain ⟨convertRun, pc, live, mem, keepMasked, sameInput, sameOutput, sameStack⟩ :=
    incrementPath base afterBranch count atBranch running loaded masked join
  obtain ⟨out, tail, stored, status, sp, mxcsr, liveOut, ret, tailFrame⟩ :=
    finishPath base s (converted afterBranch count) entry live keepMasked pc (mem.trans memory)
      (sameInput.trans input) (sameOutput.trans output) (sameStack.trans stack)
  have middle := append_retires convertRun tail
  have whole := append_retires initial middle
  have trace : Retires base (callTrace base s) s out := by
    have counts : afterBranch.regs.rsi = s.regs.rsi := input
    have counters : afterBranch.regs.rdi = s.regs.rdi := output
    have stacks : afterBranch.regs.rsp = s.regs.rsp := stack
    cases high : count.msb <;>
      simpa [callTrace, path, ← (show count = inputWord s from rfl), high, counts, counters, stacks] using whole
  have pre := conversionPreserved s count
  exact ⟨out, trace, stored, status, sp, ret, liveOut, mxcsr,
    fun r hr => (tailFrame.1 r hr).trans (pre.1 r hr),
    fun r h0 h1 => (tailFrame.2.1 r h0 h1).trans (pre.2.1 r h0 h1),
    tailFrame.2.2.1.trans pre.2.2.1, tailFrame.2.2.2.1.trans pre.2.2.2.1,
    tailFrame.2.2.2.2.1.trans pre.2.2.2.2.1, tailFrame.2.2.2.2.2.trans pre.2.2.2.2.2⟩

end Libp2p.BehaviourPenalty.X86_64
