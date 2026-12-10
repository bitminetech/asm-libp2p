import Models.PBSizeX86_64
import Proofs.PBSize
import Proofs.VarintLengthX86_64

namespace Libp2p.PBSize.X86_64

open X86
open Libp2p.VarintLength (lengthAux lengthAux_pos reference_eq_lengthAux)
open Libp2p.VarintLength.X86_64 (branch_effect jump_effect return_effect zero_effect)

private theorem and_full (v : BitVec 64) :
    v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def wordReg (first : Bool) := if first then GPR.r8 else GPR.r10

def value (s : Cpu) (first : Bool) : Val := if first then s.regs.r8 else s.regs.r10

def setValue (regs : Regs) (first : Bool) (word : Val) : Regs :=
  if first then { regs with r8 := word } else { regs with r10 := word }

set_option linter.unusedSimpArgs false in
theorem compare_effect (s : Cpu) (first : Bool) (running : s.ms = none) :
    let after := step ⟨.bin .cmp .q (.reg (wordReg first)) (.imm 128), 7⟩ s
    after.regs = s.regs ∧ after.rip = s.rip + 7#64 ∧ after.mem = s.mem ∧ after.ms = none ∧
    after.flags.cf = decide ((value s first).toNat < 128) := by
  cases first <;> simp [wordReg, value,step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, Cpu.setFlags, Cpu.setRip, Flags.sub, Flags.subCF, Flags.fromResult,
    Value.uval, Value.trunc, Size.mask, and_full]

theorem shift_effect (s : Cpu) (first : Bool) (running : s.ms = none) :
    let after := step ⟨.shift .shr .q (.reg (wordReg first)) (.imm8 7), 4⟩ s
    after.regs = setValue s.regs first (value s first >>> 7) ∧
    after.rip = s.rip + 4#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  cases first <;> simp [wordReg, value, setValue,step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Regs.get,
    Value.trunc, Size.mask, and_full, Flags.shiftCount, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.set, Value.writeView]

theorem increment_effect (s : Cpu) (running : s.ms = none) :
    let after := step ⟨.un .inc .q (.reg .rcx), 3⟩ s
    after.regs = { s.regs with rcx := s.regs.rcx + 1 } ∧
    after.rip = s.rip + 3#64 ∧ after.mem = s.mem ∧ after.ms = none := by
  simp [step, Cpu.stopped, Op.lockIllegal, running, Cpu.readOperand, Cpu.getReg, Cpu.writeOperand,
    Cpu.setFlags, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set, Flags.addResult, Value.writeView,
    Value.trunc, Size.mask, and_full]

theorem Run.trans {base : Val} {a b c : Cpu} {xs ys : List (Fin 23)}
    (ab : Run base xs a b) (bc : Run base ys b c) : Run base (xs ++ ys) a c := by
  induction ab with
  | refl => exact bc
  | next head _ ih => exact .next head (ih bc)

def loopOffset (first : Bool) : Val := if first then 22 else 40

def loopCompare (first : Bool) : Instr := ⟨.bin .cmp .q (.reg (wordReg first)) (.imm 128), 7⟩
def loopShift (first : Bool) : Instr := ⟨.shift .shr .q (.reg (wordReg first)) (.imm8 7), 4⟩
def loopBranch : Instr := ⟨.jcc .b 9, 2⟩
def loopInc : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩
def loopBack : Instr := ⟨.jmp (.rel (-18)), 2⟩

theorem loop_block {base : Val} {s : Cpu} (first : Bool)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + loopOffset first)
    (loopCanonical : canonical s.rip = true)
    (exitCanonical : canonical (s.rip + 18#64) = true) :
    let continues := 128 ≤ (value s first).toNat
    ∃ final, Run base (if continues then loopSites first else loopExitSites first) s final ∧
      final.rip = (if continues then s.rip else s.rip + 18) ∧
      final.regs = (if continues then
        { setValue s.regs first (value s first >>> 7) with rcx := s.regs.rcx + 1 }
        else s.regs) ∧ final.mem = s.mem ∧ final.ms = none := by
  dsimp only
  let a := step (loopCompare first) s
  let b := step loopBranch a
  let c := step (loopShift first) b
  let d := step loopInc c
  let e := step loopBack d
  have cmp := compare_effect s first running
  change a.regs = _ ∧ a.rip = _ ∧ a.mem = _ ∧ a.ms = _ ∧ a.flags.cf = _ at cmp
  have branch := branch_effect a cmp.2.2.2.1 (by simpa [cmp.2.1, BitVec.add_assoc] using exitCanonical)
  change b.rip = _ ∧ b.regs = _ ∧ b.mem = _ ∧ b.ms = _ at branch
  have f0 : fetch base s = some (loopCompare first) := by
    cases first
    · exact fetch_site base s 11 (by decide) loaded pc
    · exact fetch_site base s 6 (by decide) loaded pc
  have f1 : fetch base a = some loopBranch := by
    have resident : ImageLoaded base a.mem := cmp.2.2.1 ▸ loaded
    cases first
    · exact fetch_site base a 12 (by decide) resident (by simp [cmp.2.1, pc, offsets, loopOffset, BitVec.add_assoc])
    · exact fetch_site base a 7 (by decide) resident (by simp [cmp.2.1, pc, offsets, loopOffset, BitVec.add_assoc])
  have p0 : s.rip = sitePC base (loopSite first 0) := by cases first <;> exact pc
  have p1 : a.rip = sitePC base (loopSite first 1) := by
    cases first <;> simp [cmp.2.1, pc, sitePC, loopSite, offsets, loopOffset, BitVec.add_assoc] <;> rfl
  have t0 : StepAt base (loopSite first 0) s a := by
    cases first <;> exact .exec p0 running f0
  have t1 : StepAt base (loopSite first 1) a b := by
    cases first <;> exact .exec p1 cmp.2.2.2.1 f1
  by_cases cont : 128 ≤ (value s first).toNat
  · have cf : a.flags.cf = false := by rw [cmp.2.2.2.2, decide_eq_false (Nat.not_lt.mpr cont)]
    have bpc : b.rip = s.rip + 9 := by simp [branch.1, cf, cmp.2.1, BitVec.add_assoc]
    have shift := shift_effect b first branch.2.2.2
    change c.regs = _ ∧ c.rip = _ ∧ c.mem = _ ∧ c.ms = _ at shift
    have inc := increment_effect c shift.2.2.2
    change d.regs = _ ∧ d.rip = _ ∧ d.mem = _ ∧ d.ms = _ at inc
    have dpc : d.rip = s.rip + 16 := by simp [inc.2.1, shift.2.1, bpc, BitVec.add_assoc]
    have back := jump_effect d inc.2.2.2 (by simpa [dpc, BitVec.add_assoc] using loopCanonical)
    change e.rip = _ ∧ e.regs = _ ∧ e.mem = _ ∧ e.ms = _ at back
    have f2 : fetch base b = some (loopShift first) := by
      have resident : ImageLoaded base b.mem := (branch.2.2.1.trans cmp.2.2.1) ▸ loaded
      cases first
      · exact fetch_site base b 13 (by decide) resident (by simp [bpc, pc, offsets, loopOffset, BitVec.add_assoc])
      · exact fetch_site base b 8 (by decide) resident (by simp [bpc, pc, offsets, loopOffset, BitVec.add_assoc])
    have f3 : fetch base c = some loopInc := by
      have resident : ImageLoaded base c.mem := (shift.2.2.1.trans (branch.2.2.1.trans cmp.2.2.1)) ▸ loaded
      cases first
      · exact fetch_site base c 14 (by decide) resident (by simp [shift.2.1, bpc, pc, offsets, loopOffset, BitVec.add_assoc])
      · exact fetch_site base c 9 (by decide) resident (by simp [shift.2.1, bpc, pc, offsets, loopOffset, BitVec.add_assoc])
    have f4 : fetch base d = some loopBack := by
      have resident : ImageLoaded base d.mem := (inc.2.2.1.trans (shift.2.2.1.trans (branch.2.2.1.trans cmp.2.2.1))) ▸ loaded
      cases first
      · exact fetch_site base d 15 (by decide) resident (by simp [dpc, pc, offsets, loopOffset, BitVec.add_assoc])
      · exact fetch_site base d 10 (by decide) resident (by simp [dpc, pc, offsets, loopOffset, BitVec.add_assoc])
    rw [if_pos cont, if_pos cont, if_pos cont]
    have p2 : b.rip = sitePC base (loopSite first 2) := by
      cases first <;> simp [bpc, pc, sitePC, loopSite, offsets, loopOffset, BitVec.add_assoc] <;> rfl
    have p3 : c.rip = sitePC base (loopSite first 3) := by
      cases first <;> simp [shift.2.1, bpc, pc, sitePC, loopSite, offsets, loopOffset, BitVec.add_assoc] <;> rfl
    have p4 : d.rip = sitePC base (loopSite first 4) := by
      cases first <;> simp [dpc, pc, sitePC, loopSite, offsets, loopOffset, BitVec.add_assoc] <;> rfl
    have t2 : StepAt base (loopSite first 2) b c := by
      cases first <;> exact .exec p2 branch.2.2.2 f2
    have t3 : StepAt base (loopSite first 3) c d := by
      cases first <;> exact .exec p3 shift.2.2.2 f3
    have t4 : StepAt base (loopSite first 4) d e := by
      cases first <;> exact .exec p4 inc.2.2.2 f4
    refine ⟨e, .next t0 (.next t1 (.next t2 (.next t3 (.next t4 (.refl _))))), ?_, ?_,
      back.2.2.1.trans (inc.2.2.1.trans (shift.2.2.1.trans (branch.2.2.1.trans cmp.2.2.1))), back.2.2.2⟩
    · simp [back.1, dpc, BitVec.add_assoc]
    · rw [back.2.1, inc.1, shift.1, branch.2.1, cmp.1]
      cases first <;> simp [value, branch.2.1, cmp.1, setValue]
  · have cf : a.flags.cf = true := by rw [cmp.2.2.2.2, decide_eq_true (Nat.lt_of_not_ge cont)]
    rw [if_neg cont, if_neg cont, if_neg cont]
    refine ⟨b, .next t0 (.next t1 (.refl _)), ?_,
      branch.2.1.trans cmp.1, branch.2.2.1.trans cmp.2.2.1, branch.2.2.2⟩
    simp [branch.1, cf, cmp.2.1, BitVec.add_assoc]

def loopFrame (initial final : Cpu) (first : Bool) : Prop :=
  final.mem = initial.mem ∧ final.ms = initial.ms ∧
    ∀ reg : GPR, reg ≠ wordReg first → reg ≠ .rcx → final.regs.get reg = initial.regs.get reg

theorem loopFrame.trans {a b c : Cpu} {first : Bool}
    (ab : loopFrame a b first) (bc : loopFrame b c first) : loopFrame a c first :=
  ⟨bc.1.trans ab.1, bc.2.1.trans ab.2.1,
    fun reg h1 h2 => (bc.2.2 reg h1 h2).trans (ab.2.2 reg h1 h2)⟩

theorem run_loop {base : Val} {s : Cpu} (first : Bool) (fuel : Nat)
    (positive : 0 < fuel) (bound : (value s first).toNat < 128 ^ fuel)
    (loaded : ImageLoaded base s.mem) (running : s.ms = none)
    (pc : s.rip = base + loopOffset first)
    (loopCanonical : canonical s.rip = true)
    (exitCanonical : canonical (s.rip + 18#64) = true) :
    ∃ final, Run base (loopPath first (lengthAux (value s first).toNat fuel - 1)) s final ∧
      final.rip = s.rip + 18 ∧ loopFrame s final first ∧
      final.regs.rcx = s.regs.rcx + BitVec.ofNat 64 (lengthAux (value s first).toNat fuel - 1) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨next, instructions, nextPC, regs, mem, active⟩ :=
      loop_block first loaded running pc loopCanonical exitCanonical
    by_cases more : 128 ≤ (value s first).toNat
    · simp only [if_pos more] at instructions nextPC regs
      have reduced : (value next first).toNat = (value s first).toNat / 128 := by
        cases first <;>
          simp [value, regs, setValue, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have counter : next.regs.rcx = s.regs.rcx + 1 := by rw [regs]
      have positive' : 0 < fuel := by
        cases fuel with
        | zero => simp at bound; omega
        | succ n => omega
      have smaller : (value next first).toNat < 128 ^ fuel := by
        rw [reduced]
        exact (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).2 (by simpa [Nat.pow_succ] using bound)
      obtain ⟨final, history, returned, frame, bytes⟩ :=
        ih positive' smaller (mem ▸ loaded) active (nextPC.trans pc)
          (nextPC ▸ loopCanonical) (nextPC ▸ exitCanonical)
      have nextFrame : loopFrame s next first := by
        refine ⟨mem, active.trans running.symm, ?_⟩
        intro reg h1 h2
        rw [regs]
        cases first <;> cases reg <;> simp_all [setValue, wordReg, Regs.get]
      refine ⟨final, ?_, returned.trans (congrArg (· + 18) nextPC),
        nextFrame.trans frame, ?_⟩
      · rw [reduced] at history
        simp only [lengthAux, if_neg (Nat.not_lt.mpr more)]
        have positiveSteps := lengthAux_pos fuel ((value s first).toNat / 128) positive'
        have steps : 1 + lengthAux ((value s first).toNat / 128) fuel - 1 =
            (lengthAux ((value s first).toNat / 128) fuel - 1) + 1 := by omega
        simpa only [steps, loopPath, List.replicate_succ, List.flatten_cons, List.append_assoc] using
          instructions.trans history
      rw [bytes, counter, reduced]
      simp only [lengthAux, if_neg (Nat.not_lt.mpr more)]
      have nonzero := lengthAux_pos fuel ((value s first).toNat / 128) positive'
      have arith : 1 + lengthAux ((value s first).toNat / 128) fuel - 1 =
          1 + (lengthAux ((value s first).toNat / 128) fuel - 1) := by omega
      rw [arith, BitVec.ofNat_add]
      simp [BitVec.add_assoc]
    · simp only [if_neg more] at instructions nextPC regs
      refine ⟨next, ?_, nextPC, ⟨mem, active.trans running.symm, ?_⟩, ?_⟩
      · simpa [loopPath, lengthAux, Nat.lt_of_not_ge more] using instructions
      · intro reg _ _
        rw [regs]
      · simp [regs, lengthAux, Nat.lt_of_not_ge more]

set_option linter.unusedSimpArgs false in
theorem load_field (s : Cpu) (running : s.ms = none) :
    let a := step instructions[0]! s
    a.regs = { s.regs with r8 := s.mem.readSize .q s.regs.rdi } ∧ a.rip = s.rip + 3 ∧
      a.mem = s.mem ∧ a.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, and_full, Cpu.readMem, Ea.addr, Ea.offset]

set_option linter.unusedSimpArgs false in
theorem load_length (s : Cpu) (running : s.ms = none) :
    let a := step instructions[1]! s
    a.regs = { s.regs with r9 := s.mem.readSize .q s.regs.rsi } ∧ a.rip = s.rip + 3 ∧
      a.mem = s.mem ∧ a.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, and_full, Cpu.readMem, Ea.addr, Ea.offset]

set_option linter.unusedSimpArgs false in
theorem key_shift (s : Cpu) (running : s.ms = none) :
    let a := step instructions[2]! s
    a.regs = { s.regs with r8 := s.regs.r8 <<< 3 } ∧ a.rip = s.rip + 4 ∧
      a.mem = s.mem ∧ a.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, and_full, Flags.shiftCount, Cpu.undefBit, Cpu.setFlags]

set_option linter.unusedSimpArgs false in
theorem key_wire (s : Cpu) (running : s.ms = none) :
    let a := step instructions[3]! s
    a.regs = { s.regs with r8 := s.regs.r8 ||| 2 } ∧ a.rip = s.rip + 4 ∧
      a.mem = s.mem ∧ a.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, and_full, Flags.logic, Flags.fromResult, Cpu.setFlags]

set_option linter.unusedSimpArgs false in
theorem copy_length (s : Cpu) (running : s.ms = none) :
    let a := step instructions[4]! s
    a.regs = { s.regs with r10 := s.regs.r9 } ∧ a.rip = s.rip + 3 ∧
      a.mem = s.mem ∧ a.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem init_count (s : Cpu) (running : s.ms = none) :
    let a := step instructions[5]! s
    a.regs = { s.regs with rcx := 2 } ∧ a.rip = s.rip + 5 ∧
      a.mem = s.mem ∧ a.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Regs.get, Regs.set,
    Value.writeView, Value.trunc, Size.mask, and_full]

theorem enter {base : Val} {s : Cpu} (resident : ImageLoaded base s.mem)
    (running : s.ms = none) (pc : s.rip = base) :
    ∃ final, Run base [0, 1, 2, 3, 4, 5] s final ∧ final.rip = base + 22 ∧ final.mem = s.mem ∧ final.ms = none ∧
      final.regs = { s.regs with
        r8 := (s.mem.readSize .q s.regs.rdi <<< 3) ||| 2, r9 := s.mem.readSize .q s.regs.rsi,
        r10 := s.mem.readSize .q s.regs.rsi, rcx := 2 } := by
  let a := step instructions[0]! s
  have aState := load_field s running
  have aFetch := fetch_site base s 0 (by decide) resident (by simpa [offsets] using pc)
  have aMem : a.mem = s.mem := aState.2.2.1
  have aPC : a.rip = base + BitVec.ofNat 64 offsets[1] := by
    rw [aState.2.1, pc]
    simp [offsets]
  let b := step instructions[1]! a
  have bState := load_length a aState.2.2.2
  have bFetch := fetch_site base a 1 (by decide) (aMem ▸ resident) aPC
  have bMem : b.mem = s.mem := bState.2.2.1.trans aMem
  have bPC : b.rip = base + BitVec.ofNat 64 offsets[2] := by
    rw [bState.2.1, aPC]
    simp [offsets, BitVec.add_assoc]
  let c := step instructions[2]! b
  have cState := key_shift b bState.2.2.2
  have cFetch := fetch_site base b 2 (by decide) (bMem ▸ resident) bPC
  have cMem : c.mem = s.mem := cState.2.2.1.trans bMem
  have cPC : c.rip = base + BitVec.ofNat 64 offsets[3] := by
    rw [cState.2.1, bPC]
    simp [offsets, BitVec.add_assoc]
  let d := step instructions[3]! c
  have dState := key_wire c cState.2.2.2
  have dFetch := fetch_site base c 3 (by decide) (cMem ▸ resident) cPC
  have dMem : d.mem = s.mem := dState.2.2.1.trans cMem
  have dPC : d.rip = base + BitVec.ofNat 64 offsets[4] := by
    rw [dState.2.1, cPC]
    simp [offsets, BitVec.add_assoc]
  let e := step instructions[4]! d
  have eState := copy_length d dState.2.2.2
  have eFetch := fetch_site base d 4 (by decide) (dMem ▸ resident) dPC
  have eMem : e.mem = s.mem := eState.2.2.1.trans dMem
  have ePC : e.rip = base + BitVec.ofNat 64 offsets[5] := by
    rw [eState.2.1, dPC]
    simp [offsets, BitVec.add_assoc]
  let f := step instructions[5]! e
  have fState := init_count e eState.2.2.2
  have fFetch := fetch_site base e 5 (by decide) (eMem ▸ resident) ePC
  have fMem : f.mem = s.mem := fState.2.2.1.trans eMem
  have fPC : f.rip = base + BitVec.ofNat 64 offsets[6] := by
    rw [fState.2.1, ePC]
    simp [offsets, BitVec.add_assoc]
  refine ⟨f,  .next (.exec (by simpa [sitePC, offsets] using pc) running aFetch) (.next (.exec aPC aState.2.2.2 bFetch)
    (.next (.exec bPC bState.2.2.2 cFetch) (.next (.exec cPC cState.2.2.2 dFetch)
    (.next (.exec dPC dState.2.2.2 eFetch) (.next (.exec ePC eState.2.2.2 fFetch) (.refl _)))))), fPC, fMem, fState.2.2.2, ?_⟩
  rw [fState.1, eState.1, dState.1, cState.1, bState.1, aState.1, aMem]

set_option linter.unusedSimpArgs false in
theorem add_size (s : Cpu) (running : s.ms = none) :
    let a := step instructions[16]! s
    a.regs = { s.regs with r9 := s.regs.r9 + s.regs.rcx } ∧ a.rip = s.rip + 3 ∧
      a.mem = s.mem ∧ a.ms = none ∧
      a.flags.cf = decide (2^64 ≤ s.regs.r9.toNat + s.regs.rcx.toNat) := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setFlags, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Flags.add, Flags.addResult, Flags.addCF, Flags.fromResult, Value.writeView, Value.uval,
    Value.trunc, Size.mask, and_full]

theorem check_carry (s : Cpu) (running : s.ms = none)
    (target : canonical (s.rip + 8#64) = true) :
    let a := step instructions[17]! s
    a.rip = (if s.flags.cf then s.rip + 8 else s.rip + 2) ∧
    a.regs = s.regs ∧ a.mem = s.mem ∧ a.ms = none := by
  cases cf : s.flags.cf <;>
    simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, Cpu.setRip, Cpu.setRipChecked,
      Cc.eval, BitVec.add_assoc, cf, target]

set_option linter.unusedSimpArgs false in
theorem store_size (s : Cpu) (running : s.ms = none) :
    let a := step instructions[18]! s
    a.mem = s.mem.writeSize .q s.regs.rdx s.regs.r9 ∧
      a.rip = s.rip + 3 ∧ a.regs = s.regs ∧ a.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Cpu.getReg, Regs.get,
    Ea.addr, Ea.offset, Value.trunc, Size.mask, and_full]

set_option linter.unusedSimpArgs false in
theorem set_overflow (s : Cpu) (running : s.ms = none) :
    let a := step instructions[21]! s
    a.regs = { s.regs with rax := 5 } ∧ a.rip = s.rip + 5 ∧ a.mem = s.mem ∧ a.ms = none := by
  simp [instructions, step, Cpu.stopped, Op.lockIllegal, running, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set,
    Value.writeView, Value.trunc, Size.mask]

abbrev overflows (s : Cpu) := 2^64 ≤ s.regs.r9.toNat + s.regs.rcx.toNat

theorem finish {base : Val} {s : Cpu} (resident : ImageLoaded base s.mem)
    (running : s.ms = none) (pc : s.rip = base + 58)
    (canonicalBranch : canonical (base + 69) = true)
    (canonicalReturn : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (storeSafe : ∀ word, let updated := s.mem.writeSize .q s.regs.rdx word
      ImageLoaded base updated ∧ updated.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp) :
    ∃ final, Run base (finishPath (decide (overflows s))) s final ∧ final.rip = s.mem.readSize .q s.regs.rsp ∧
      final.regs = { s.regs with
        r9 := s.regs.r9 + s.regs.rcx, rax := if overflows s then 5 else 0,
        rsp := s.regs.rsp + 8 } ∧ final.ms = none ∧
      final.mem = if overflows s then s.mem else s.mem.writeSize .q s.regs.rdx (s.regs.r9 + s.regs.rcx) := by
  let a := step instructions[16]! s
  let b := step instructions[17]! a
  have add := add_size s running
  change a.regs = _ ∧ a.rip = _ ∧ a.mem = _ ∧ a.ms = _ ∧ a.flags.cf = _ at add
  have branch := check_carry a add.2.2.2.1
    (by simpa [add.2.1, pc, BitVec.add_assoc] using canonicalBranch)
  change b.rip = _ ∧ b.regs = _ ∧ b.mem = _ ∧ b.ms = _ at branch
  have aFetch := fetch_site base s 16 (by decide) resident pc
  have bFetch := fetch_site base a 17 (by decide) (add.2.2.1 ▸ resident)
    (by simp [add.2.1, pc, offsets, BitVec.add_assoc])
  have aPC : a.rip = sitePC base 17 := by
    change a.rip = base + 61
    simp [add.2.1, pc, BitVec.add_assoc]
  have bMem : b.mem = s.mem := branch.2.2.1.trans add.2.2.1
  have bRegs : b.regs = { s.regs with r9 := s.regs.r9 + s.regs.rcx } := branch.2.1.trans add.1
  by_cases over : overflows s
  · let c := step instructions[21]! b
    let d := step instructions[22]! c
    have cState := set_overflow b branch.2.2.2
    change c.regs = _ ∧ c.rip = _ ∧ c.mem = _ ∧ c.ms = _ at cState
    have bPC : b.rip = base + 69 := by
      rw [branch.1, add.2.2.2.2, decide_eq_true over, if_pos rfl, add.2.1, pc]
      simp [BitVec.add_assoc]
    have cFetch := fetch_site base b 21 (by decide) (bMem ▸ resident) bPC
    have dFetch := fetch_site base c 22 (by decide) ((cState.2.2.1.trans bMem) ▸ resident)
      (by simp [cState.2.1, bPC, offsets, BitVec.add_assoc])
    have frame := return_effect c cState.2.2.2 (by
      simpa [cState.2.2.1, bMem, cState.1, bRegs] using canonicalReturn)
    change d.rip = _ ∧ d.mem = _ ∧ d.regs = _ ∧ d.ms = _ at frame
    have cPC : c.rip = sitePC base 22 := by
      change c.rip = base + 74
      simp [cState.2.1, bPC, BitVec.add_assoc]
    rw [decide_eq_true over]
    refine ⟨d, .next (.exec pc running aFetch)
      (.next (.exec aPC add.2.2.2.1 bFetch)
      (.next (.exec bPC branch.2.2.2 cFetch)
      (.next (.exec cPC cState.2.2.2 dFetch) (.refl _)))), ?_, ?_, frame.2.2.2, ?_⟩
    · rw [frame.1, cState.2.2.1, bMem, cState.1, bRegs]
    · rw [frame.2.2.1, cState.1, bRegs, if_pos over]
    · rw [frame.2.1, cState.2.2.1, bMem, if_pos over]
  · let c := step instructions[18]! b
    let d := step instructions[19]! c
    let e := step instructions[20]! d
    have bPC : b.rip = base + 63 := by
      rw [branch.1, add.2.2.2.2, decide_eq_false over, if_neg (by decide), add.2.1, pc]
      simp [BitVec.add_assoc]
    have cState := store_size b branch.2.2.2
    change c.mem = _ ∧ c.rip = _ ∧ c.regs = _ ∧ c.ms = _ at cState
    have dState := zero_effect c cState.2.2.2
    change d.regs = _ ∧ d.rip = _ ∧ d.mem = _ ∧ d.ms = _ at dState
    have cMem : c.mem = s.mem.writeSize .q s.regs.rdx (s.regs.r9 + s.regs.rcx) := by
      rw [cState.1, bMem, bRegs]
    have safe := storeSafe (s.regs.r9 + s.regs.rcx)
    have cFetch := fetch_site base b 18 (by decide) (bMem ▸ resident) bPC
    have dFetch := fetch_site base c 19 (by decide) (cMem ▸ safe.1)
      (by simp [cState.2.1, bPC, offsets, BitVec.add_assoc])
    have eFetch := fetch_site base d 20 (by decide) ((dState.2.2.1.trans cMem) ▸ safe.1)
      (by simp [dState.2.1, cState.2.1, bPC, offsets, BitVec.add_assoc])
    have frame := return_effect d dState.2.2.2 (by
      simpa [dState.2.2.1, cMem, dState.1, cState.2.2.1, bRegs, safe.2] using canonicalReturn)
    change e.rip = _ ∧ e.mem = _ ∧ e.regs = _ ∧ e.ms = _ at frame
    have cPC : c.rip = sitePC base 19 := by
      change c.rip = base + 66
      simp [cState.2.1, bPC, BitVec.add_assoc]
    have dPC : d.rip = sitePC base 20 := by
      change d.rip = base + 68
      simp [dState.2.1, cState.2.1, bPC, BitVec.add_assoc]
    rw [decide_eq_false over]
    refine ⟨e, .next (.exec pc running aFetch)
      (.next (.exec aPC add.2.2.2.1 bFetch)
      (.next (.exec bPC branch.2.2.2 cFetch)
      (.next (.exec cPC cState.2.2.2 dFetch)
      (.next (.exec dPC dState.2.2.2 eFetch) (.refl _))))), ?_, ?_, frame.2.2.2, ?_⟩
    · rw [frame.1, dState.2.2.1, cMem, dState.1, cState.2.2.1, bRegs]
      exact safe.2
    · rw [frame.2.2.1, dState.1, cState.2.2.1, bRegs, if_neg over]
    · rw [frame.2.1, dState.2.2.1, cMem, if_neg over]

theorem invocation {base : Val} {s : Cpu}
    (resident : ImageLoaded base s.mem) (running : s.ms = none) (pc : s.rip = base)
    (keyCanonical : canonical (base + 22) = true)
    (lengthCanonical : canonical (base + 40) = true)
    (finishCanonical : canonical (base + 58) = true)
    (overflowCanonical : canonical (base + 69) = true)
    (returnCanonical : canonical (s.mem.readSize .q s.regs.rsp) = true)
    (storeSafe : ∀ word, let updated := s.mem.writeSize .q s.regs.rdx word
      ImageLoaded base updated ∧ updated.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp) :
    let field := UInt64.ofNat (s.mem.readSize .q s.regs.rdi).toNat
    let length := UInt64.ofNat (s.mem.readSize .q s.regs.rsi).toNat
    ∃ final, Run base (callPath field length) s final ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧ final.regs.rsp = s.regs.rsp + 8 ∧
      final.regs.rax = sizeStatus field length ∧
      final.mem = match result field length with
        | none => s.mem
        | some word => s.mem.writeSize .q s.regs.rdx word.toBitVec := by
  obtain ⟨a, entered, aPC, aMem, aLive, aRegs⟩ := enter resident running pc
  have bound (word : Val) : word.toNat < 128 ^ 10 := by have := word.isLt; omega
  have canonicalA : canonical a.rip = true := aPC ▸ keyCanonical
  have canonicalB : canonical (a.rip + 18#64) = true := by
    simpa [aPC, BitVec.add_assoc] using lengthCanonical
  obtain ⟨b, firstLoop, bPC, bFrame, bCount⟩ := run_loop true 10 (by decide) (bound _)
    (aMem ▸ resident) aLive aPC canonicalA canonicalB
  have bPC' : b.rip = base + 40 := by rw [bPC, aPC]; simp [BitVec.add_assoc]
  have canonicalC : canonical (b.rip + 18#64) = true := by
    simpa [bPC', BitVec.add_assoc] using finishCanonical
  obtain ⟨c, secondLoop, cPC, cFrame, cCount⟩ := run_loop false 10 (by decide) (bound _)
    ((bFrame.1.trans aMem) ▸ resident) (bFrame.2.1.trans aLive) bPC' (bPC' ▸ lengthCanonical) canonicalC
  have cPC' : c.rip = base + 58 := by rw [cPC, bPC']; simp [BitVec.add_assoc]
  have cMem : c.mem = s.mem := cFrame.1.trans (bFrame.1.trans aMem)
  have cLive : c.ms = none := cFrame.2.1.trans (bFrame.2.1.trans aLive)
  have keep (reg : GPR) (key : reg ≠ wordReg true) (payload : reg ≠ wordReg false)
      (count : reg ≠ .rcx) : c.regs.get reg = a.regs.get reg :=
    (cFrame.2.2 reg payload count).trans (bFrame.2.2 reg key count)
  have rsp : c.regs.rsp = s.regs.rsp := by
    have preserved := keep .rsp (by decide) (by decide) (by decide)
    change c.regs.rsp = a.regs.rsp at preserved
    simpa [aRegs] using preserved
  have out : c.regs.rdx = s.regs.rdx := by
    have preserved := keep .rdx (by decide) (by decide) (by decide)
    change c.regs.rdx = a.regs.rdx at preserved
    simpa [aRegs] using preserved
  let rawField := s.mem.readSize .q s.regs.rdi
  let rawLength := s.mem.readSize .q s.regs.rsi
  let field := UInt64.ofNat rawField.toNat
  let length := UInt64.ofNat rawLength.toNat
  have lengthWord : length.toBitVec = rawLength := by change BitVec.ofNat 64 rawLength.toNat = _; simp
  have originalLength : c.regs.r9 = length.toBitVec := by
    have preserved := keep .r9 (by decide) (by decide) (by decide)
    change c.regs.r9 = a.regs.r9 at preserved
    simpa [aRegs, lengthWord, rawLength] using preserved
  have firstValue : value a true = (key field).toBitVec := by
    simp only [value, if_true, aRegs]
    exact key_word rawField
  have secondValue : value b false = length.toBitVec := by
    have preserved := bFrame.2.2 .r10 (by decide) (by decide)
    change b.regs.r10 = a.regs.r10 at preserved
    simpa [aRegs, value, lengthWord, rawLength] using preserved
  have overhead : c.regs.rcx = BitVec.ofNat 64 (VarintLength.reference (key field) + VarintLength.reference length) := by
    have init : a.regs.rcx = 2 := by rw [aRegs]
    rw [cCount, bCount, init, firstValue, secondValue]
    change (BitVec.ofNat 64 2 + BitVec.ofNat 64 (lengthAux (key field).toNat 10 - 1)) +
      BitVec.ofNat 64 (lengthAux length.toNat 10 - 1) = _
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    simp only [reference_eq_lengthAux]
    congr 1
    have x := lengthAux_pos 10 (key field).toNat (by decide)
    have y := lengthAux_pos 10 length.toNat (by decide)
    change 2 + (lengthAux (key field).toNat 10 - 1) + (lengthAux length.toNat 10 - 1) = _
    omega
  have safe : ∀ word, let updated := c.mem.writeSize .q c.regs.rdx word
      ImageLoaded base updated ∧ updated.readSize .q c.regs.rsp = c.mem.readSize .q c.regs.rsp := by
    intro word
    simpa [cMem, out, rsp] using storeSafe word
  obtain ⟨final, retired, returned, regs, active, mem⟩ :=
    finish (cMem ▸ resident) cLive cPC' overflowCanonical
      (by simpa [cMem, rsp] using returnCanonical) safe
  have pack := pack_output field length c.regs.rcx overhead
  have overflow_iff : overflows c ↔ ¬size field length < 2^64 := by
    unfold overflows
    rw [originalLength]
    exact pack.1
  refine ⟨final, ?_, by simpa [cMem, rsp] using returned, active, ?_, ?_, ?_⟩
  · change Run base (callPath field length) s final
    have exactOverflow : decide (overflows c) = decide (2^64 ≤ size field length) := by
      by_cases over : overflows c
      · rw [decide_eq_true over, decide_eq_true (Nat.not_lt.mp (overflow_iff.mp over))]
      · rw [decide_eq_false over, decide_eq_false (fun h => over (overflow_iff.mpr (Nat.not_lt.mpr h)))]
    rw [firstValue] at firstLoop
    rw [secondValue] at secondLoop
    rw [exactOverflow] at retired
    rw [callPath, reference_eq_lengthAux, reference_eq_lengthAux]
    exact ((entered.trans firstLoop).trans secondLoop).trans retired
  · rw [regs, rsp]
  · change final.regs.rax = sizeStatus field length
    by_cases over : overflows c
    · rw [regs, if_pos over, sizeStatus, result, if_neg (overflow_iff.mp over)]
    · have fits : size field length < 2^64 := Nat.lt_of_not_ge (fun h => over (overflow_iff.mpr (Nat.not_lt.mpr h)))
      rw [regs, if_neg over, sizeStatus, result, if_pos fits]
  · change final.mem = match result field length with
      | none => s.mem
      | some word => s.mem.writeSize .q s.regs.rdx word.toBitVec
    by_cases over : overflows c
    · rw [mem, if_pos over, cMem, result, if_neg (overflow_iff.mp over)]
    · have fits : size field length < 2^64 := Nat.lt_of_not_ge (fun h => over (overflow_iff.mpr (Nat.not_lt.mpr h)))
      rw [mem, if_neg over, cMem, out, originalLength, pack.2, result, if_pos fits]

end Libp2p.PBSize.X86_64
