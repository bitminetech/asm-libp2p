import Requirements.TopicTidyX86_64
import Proofs.ShellAddressX86_64Steps
import Proofs.ShellSizeX86_64Steps
import Proofs.VarintLengthX86_64Concurrency
import Reference.TopicTidy

namespace Libp2p.TopicTidy.X86_64

open X86
open Libp2p.ShellSize.X86_64 (mov_load return_step zero_reg32 conditional_branch checked_branch)

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay (step (instructions)[i]! s) rest

inductive Ready (base topic stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready base topic stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < (offsets).length) (loaded : ImageLoaded base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i])
      (event : observation s (instructions)[i]! = eventAt base topic stack i)
      (ready : Ready base topic stack (step (instructions)[i]! s) rest) :
      Ready base topic stack s (i :: rest)

theorem Ready.retires {base topic stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base topic stack s indices) : Runs base indices.length s (replay s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site base s i bound loaded pc) ih

theorem Ready.observed {base topic stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base topic stack s indices) :
    Retires base (indices.map (eventAt base topic stack)) s (replay s indices) := by
  induction ready with
  | done => exact .done _
  | @next s i rest bound loaded running pc event _ ih =>
    simp only [List.map_cons, replay]
    rw [← event]
    have bound' : i < (instructions).length := bound
    have fetched := fetch_site base s i bound loaded pc
    simp only [getElem!_pos (instructions) i bound'] at fetched ih ⊢
    exact .next (.exec ⟨i, bound'⟩ running fetched) ih

set_option linter.unnecessarySimpa false in
@[simp] private theorem get_quad (s : Cpu) (dst src : GPR) (v : Val) :
    (s.setReg .q dst v).regs.get src = if src = dst then v else s.regs.get src := by
  by_cases h : src = dst
  · subst src
    simpa [Cpu.getReg] using
      Cpu.getReg_setReg_same s .q dst v
  · simpa [Cpu.getReg, h] using
      Cpu.getReg_setReg_ne s .q .q dst src v (Ne.symm h)

@[simp] private theorem setRip_ms (s : Cpu) (target : Val) : (s.setRip target).ms = s.ms := rfl
@[simp] private theorem setFlags_ms (s : Cpu) (f : Flags) : (s.setFlags f).ms = s.ms := rfl

theorem runs_deterministic {base : Val} {n : Nat} {s left right : Cpu}
    (a : Runs base n s left) (b : Runs base n s right) : left = right := by
  induction a generalizing right with
  | refl => cases b; rfl
  | step running fetched next ih =>
    cases b with
    | step _ other suffix =>
      rw [fetched] at other
      cases other
      exact ih suffix

open Libp2p.VarintLength.X86_64 (ambient writeN_outside may_readN)

def zeroState (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)


def orWord (s : Cpu) (offset : Val) : Cpu :=
  let v := s.regs.rax ||| field s offset
  ((s.undefBit.2.setFlags (Flags.logic .q v s.undefBit.1 s.flags)).setReg .q .rax v).setRip (s.rip + 7)

set_option linter.unusedSimpArgs false in
theorem combine (s : Cpu) (offset : Val) (live : s.ms = none) :
    step ⟨.bin .or .q (.reg .rax) (.mem {base := some .rdi, disp := offset}), 7⟩ s = orWord s offset := by
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Cpu.getReg,
    orWord, field]

def clearUsed (s : Cpu) : Cpu :=
  ({s with mem := s.mem.writeSize .q s.regs.rdi 0} : Cpu).setRip (s.rip + 7)

set_option linter.unusedSimpArgs false in
theorem clear (s : Cpu) (live : s.ms = none) :
    step instructions[5]! s = clearUsed s := by
  change step ⟨.mov .q (.mem {base := some .rdi}) (.imm 0), 7⟩ s = _
  simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.writeMem, Ea.addr, Ea.offset, Regs.get, clearUsed]

private theorem preserve_code (base : Val) (s : Cpu) (entry : Entry base s) :
    ImageLoaded base (s.mem.writeSize .q s.regs.rdi 0) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact (entry.usedOwned ⟨j, jInside⟩).1 ⟨⟨i, inside⟩, hit.symm⟩

private theorem preserve_return (base : Val) (s : Cpu) (entry : Entry base s) :
    (s.mem.writeSize .q s.regs.rdi 0).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact (entry.usedOwned ⟨j, jInside⟩).2 ⟨⟨i, inside⟩, hit.symm⟩

def finalState (s : Cpu) : Cpu := replay s (path s)

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 8000000 in
theorem execution (base : Val) (s : Cpu) (entry : Entry base s) :
    Ready base s.regs.rdi s.regs.rsp s (path s) ∧
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits := by
  let a := (s.setReg .q .rax (field s 8)).setRip (s.rip + 4)
  let b := orWord a 312
  let c := orWord b 288
  let d := orWord c 296
  have live := entry.running
  have h0 : step instructions[0]! s = a := mov_load s .rax .rdi 8 4 live
  have h1 : step instructions[1]! a = b := combine a 312 live
  have h2 : step instructions[2]! b = c := combine b 288 live
  have h3 : step instructions[3]! c = d := combine c 296 live
  have dPC : d.rip = base + 25 := by
    change s.rip + 4 + 7 + 7 + 7 = _
    rw [entry.pc]
    simp only [BitVec.add_assoc]
    rfl
  have test : d.flags.zf = ((field s 8 ||| field s 312 ||| field s 288 ||| field s 296) == 0) := by
    change (Flags.logic .q _ _ _).zf = _
    simp only [Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]
    rfl
  have gateEq := gate (field s 8) (field s 312) (field s 288) (field s 296)
  by_cases canRelease : release s
  · let e := d.setRip (base + 27)
    have z : d.flags.zf = true := by
      rw [test]
      exact beq_iff_eq.mpr (gateEq.mpr canRelease)
    have h4 : step instructions[4]! d = e := by
      change step ⟨.jcc .ne 7, 2⟩ d = _
      rw [conditional_branch d .ne 7 2 live]
      simp only [Cc.eval, z, Bool.not_true, Bool.false_eq_true, if_false, dPC, BitVec.add_assoc]
      rfl
    let g := clearUsed e
    have h5 : step instructions[5]! e = g := clear e live
    let clean := zeroState g
    have h6 : step instructions[6]! g = clean := zero_reg32 g .rax 2 live
    have stack : clean.mem.readSize .q clean.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      preserve_return base s entry
    have h7 : step instructions[7]! clean =
        (clean.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
      change step ⟨.ret, 1⟩ clean = _
      rw [return_step clean live (by rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
      rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]
      rfl
    have path_eq : path s = [0,1,2,3,4,5,6,7] :=
      if_pos canRelease
    have memory_eq : referenceMemory s = s.mem.writeSize .q s.regs.rdi 0 :=
      if_pos canRelease
    have imageAfter : ImageLoaded base (s.mem.writeSize .q s.regs.rdi 0) :=
      preserve_code base s entry
    rw [path_eq]
    constructor
    · refine Ready.next (i := 0) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h0]
      refine Ready.next (i := 1) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h1]
      refine Ready.next (i := 2) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h2]
      refine Ready.next (i := 3) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h3]
      refine Ready.next (i := 4) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h4]
      refine Ready.next (i := 5) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h5]
      refine Ready.next (i := 6) (by decide) imageAfter live
        (by simp [offsets, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h6]
      refine Ready.next (i := 7) (by decide) imageAfter live
        (by simp [offsets, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h7]
      exact .done _
    · unfold finalState
      rw [path_eq]
      simp only [replay, h0, h1, h2, h3, h4, h5, h6, h7]
      rw [memory_eq]
      refine ⟨rfl, rfl, rfl, rfl, live, ?_, rfl, rfl⟩
      intro r outside
      cases r <;> simp_all [Regs.get, Cpu.setReg, Regs.set, Cpu.setRip, clean, zeroState, g, clearUsed, e, d, c, b, a, orWord]
  · let e := d.setRip (base + 34)
    have z : d.flags.zf = false := by
      rw [test]
      exact Bool.eq_false_iff.mpr (fun h => canRelease (gateEq.mp (beq_iff_eq.mp h)))
    have h4 : step instructions[4]! d = e := by
      change step ⟨.jcc .ne 7, 2⟩ d = _
      rw [conditional_branch d .ne 7 2 live]
      simp only [Cc.eval, z, Bool.not_false, if_true, dPC, BitVec.add_assoc]
      exact checked_branch _ _ entry.branchCanonical
    let clean := zeroState e
    have h6 : step instructions[6]! e = clean := zero_reg32 e .rax 2 live
    have stack : clean.mem.readSize .q clean.regs.rsp = s.mem.readSize .q s.regs.rsp :=
      rfl
    have h7 : step instructions[7]! clean =
        (clean.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp) := by
      change step ⟨.ret, 1⟩ clean = _
      rw [return_step clean live (by rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
      rw [show clean.regs.get .rsp = clean.regs.rsp from rfl, stack]
      rfl
    have path_eq : path s = [0,1,2,3,4,6,7] :=
      if_neg canRelease
    have memory_eq : referenceMemory s = s.mem :=
      if_neg canRelease
    have imageAfter : ImageLoaded base s.mem :=
      entry.loaded
    rw [path_eq]
    constructor
    · refine Ready.next (i := 0) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h0]
      refine Ready.next (i := 1) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h1]
      refine Ready.next (i := 2) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h2]
      refine Ready.next (i := 3) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h3]
      refine Ready.next (i := 4) (by decide) entry.loaded live
        (by simp [offsets, clean, zeroState, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h4]
      refine Ready.next (i := 6) (by decide) imageAfter live
        (by simp [offsets, clean, zeroState, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h6]
      refine Ready.next (i := 7) (by decide) imageAfter live
        (by simp [offsets, clean, zeroState, e, d, c, b, a, orWord, entry.pc, BitVec.add_assoc, Cpu.setRip, Cpu.setReg])
        (by simp [observation, eventAt, offsets, instructions, sites, clean, zeroState, e, d, c, b, a, orWord, entry.pc,
          BitVec.add_assoc, YamuxHeader.X86_64.candidateDataAccess, YamuxHeader.X86_64.operandAccess,
          Ea.addr, Ea.offset, Cpu.setRip, Cpu.setReg, Regs.set, Regs.get, Cpu.setFlags, Cpu.undefBit, Cpu.getReg]) ?_
      rw [h7]
      exact .done _
    · unfold finalState
      rw [path_eq]
      simp only [replay, h0, h1, h2, h3, h4, h6, h7]
      rw [memory_eq]
      refine ⟨rfl, rfl, rfl, rfl, live, ?_, rfl, rfl⟩
      intro r outside
      cases r <;> simp_all [Regs.get, Cpu.setReg, Regs.set, Cpu.setRip, clean, zeroState, e, d, c, b, a, orWord]

theorem observed_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Retires base (callTrace base s) s (finalState s) :=
  (execution base s entry).1.observed

theorem actual_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Runs base (path s).length s (finalState s) :=
  (execution base s entry).1.retires

theorem refinement (base : Val) (s : Cpu) (entry : Entry base s) :
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits :=
  (execution base s entry).2

end Libp2p.TopicTidy.X86_64
