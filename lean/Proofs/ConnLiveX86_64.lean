import Requirements.ConnLiveX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.VarintLengthX86_64Concurrency
import Reference.ConnLive

namespace Libp2p.ConnLive.X86_64

open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store mov_reg return_step zero_reg32 condition_below)

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay (step (instructions)[i]! s) rest

inductive Ready (base input output stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready base input output stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < (offsets).length) (loaded : ImageLoaded base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i])
      (event : observation s (instructions)[i]! = eventAt base input output stack i)
      (ready : Ready base input output stack (step (instructions)[i]! s) rest) :
      Ready base input output stack s (i :: rest)

theorem Ready.retires {base input output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base input output stack s indices) : Runs base indices.length s (replay s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site base s i bound loaded pc) ih

theorem Ready.observed {base input output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base input output stack s indices) :
    Retires base (indices.map (eventAt base input output stack)) s (replay s indices) := by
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

def subtract (s : Cpu) : Cpu :=
  ((s.setFlags (Flags.sub .q s.regs.rdx 3 s.flags)).setReg .q .rdx (s.regs.rdx - 3)).setRip (s.rip + 4)

def compare (s : Cpu) : Cpu :=
  (s.setFlags (Flags.sub .q s.regs.rdx 4 s.flags)).setRip (s.rip + 4)

set_option linter.unusedSimpArgs false in
theorem subtract_step (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rdx) (.imm 3), 4⟩ s = subtract s := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.subResult, Value.trunc_q, subtract]

set_option linter.unusedSimpArgs false in
theorem compare_step (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .cmp .q (.reg .rdx) (.imm 4), 4⟩ s = compare s := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Regs.get, Value.trunc_q, compare]

set_option linter.unusedSimpArgs false in
theorem one_step (s : Cpu) (running : s.ms = none) :
    step ⟨.mov .d (.reg .rcx) (.imm 1), 5⟩ s = (s.setReg .d .rcx 1).setRip (s.rip + 5) := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Regs.get] <;> rfl

def zeroState (s : Cpu) : Cpu :=
  ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rax 0).setRip (s.rip + 2)

set_option linter.unusedSimpArgs false in
theorem clamp_step (s : Cpu) (running : s.ms = none) :
    step ⟨.cmov .b .q .rax (.reg .rcx), 4⟩ s =
      (s.setReg .q .rax (if Cc.eval .b s.flags then s.regs.rcx else s.regs.rax)).setRip (s.rip + 4) := by
  cases choice : Cc.eval .b s.flags <;> simp [step, Cpu.stopped, running, choice, Op.lockIllegal,
    Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView, Regs.get]

private theorem preserve_code (base : Val) (s : Cpu) (entry : Entry base s) :
    ImageLoaded base (referenceMemory s) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have inside : i < image.length := List.mem_range.mp member
  rw [referenceMemory, Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact (entry.outputOwned ⟨j, jInside⟩).1 ⟨⟨i, inside⟩, hit.symm⟩

private theorem preserve_return (base : Val) (s : Cpu) (entry : Entry base s) :
    (referenceMemory s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  rw [referenceMemory, Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact (entry.outputOwned ⟨j, jInside⟩).2.2 ⟨⟨i, inside⟩, hit.symm⟩

def finalState (s : Cpu) : Cpu := replay s path

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
set_option maxHeartbeats 1200000 in
theorem execution (base : Val) (s : Cpu) (entry : Entry base s) :
    Ready base s.regs.rdi s.regs.rsi s.regs.rsp s path ∧
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rdx, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits := by
  let p := phase s
  let a := (s.setReg .q .rdx p).setRip (s.rip + 3)
  let b := subtract a
  let c := zeroState b
  let d := (c.setReg .d .rcx 1).setRip (c.rip + 5)
  let e := compare d
  let f := (e.setReg .q .rax (reference p)).setRip (e.rip + 4)
  let g := ({f with mem := referenceMemory s}).setRip (f.rip + 3)
  let k := zeroState g
  have live := entry.running
  have pc := entry.pc
  have h0 : step instructions[0]! s = a := by
    change step ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 0}), 3⟩ s = _
    rw [mov_load s .rdx .rdi 0 3 live]
    simp [a, p, phase] <;> rfl
  have h1 : step instructions[1]! a = b := subtract_step a live
  have h2 : step instructions[2]! b = c := zero_reg32 b .rax 2 live
  have h3 : step instructions[3]! c = d := one_step c live
  have h4 : step instructions[4]! d = e := compare_step d live
  have h5 : step instructions[5]! e = f := by
    change step ⟨.cmov .b .q .rax (.reg .rcx), 4⟩ e = _
    rw [clamp_step e live]
    have flags : e.flags = Flags.sub .q (p - 3) 4 d.flags := rfl
    rw [flags, condition_below]
    simp only [show e.regs.rax = 0 from rfl, show e.regs.rcx = 1 from rfl,
      decide_eq_true_eq, ← BitVec.lt_def]
    exact congrArg (fun v => (e.setReg .q .rax v).setRip (e.rip + 4)) (within_word p)
  have h6 : step instructions[6]! f = g := by
    change step ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rax), 3⟩ f = _
    rw [mov_store f .rax .rsi 0 3 live]
    rw [show f.regs.get .rsi = s.regs.rsi from rfl, show f.regs.get .rax = reference p from rfl]
    have add0 : s.regs.rsi + (0 : Val) = s.regs.rsi := BitVec.add_zero _
    rw [add0]
    rfl
  have h7 : step instructions[7]! g = k := zero_reg32 g .rax 2 live
  have stack : k.mem.readSize .q k.regs.rsp = s.mem.readSize .q s.regs.rsp := preserve_return base s entry
  have h8 : step instructions[8]! k =
      ((k.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)) := by
    change step ⟨.ret, 1⟩ k = _
    rw [return_step k live (by rw [show k.regs.get .rsp = k.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
    rw [show k.regs.get .rsp = k.regs.rsp from rfl, stack]
    rfl
  have aPC : a.rip = base + 3 := by
    change s.rip + 3 = _
    rw [pc]
  have bPC : b.rip = base + 7 := by
    change a.rip + 4 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.rip = base + 9 := by
    change b.rip + 2 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have dPC : d.rip = base + 14 := by
    change c.rip + 5 = _
    rw [cPC, BitVec.add_assoc]
    rfl
  have ePC : e.rip = base + 18 := by
    change d.rip + 4 = _
    rw [dPC, BitVec.add_assoc]
    rfl
  have fPC : f.rip = base + 22 := by
    change e.rip + 4 = _
    rw [ePC, BitVec.add_assoc]
    rfl
  have gPC : g.rip = base + 25 := by
    change f.rip + 3 = _
    rw [fPC, BitVec.add_assoc]
    rfl
  have kPC : k.rip = base + 27 := by
    change g.rip + 2 = _
    rw [gPC, BitVec.add_assoc]
    rfl
  have written := preserve_code base s entry
  constructor
  · unfold path
    refine .next (by decide) entry.loaded live (by change s.rip = base + 0#64; simpa using pc) ?_ ?_
    · unfold observation eventAt
      rw [pc]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h0]
    refine .next (by decide) entry.loaded live (by simpa using aPC) ?_ ?_
    · unfold observation eventAt
      rw [aPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h1]
    refine .next (by decide) entry.loaded live (by simpa using bPC) ?_ ?_
    · unfold observation eventAt
      rw [bPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h2]
    refine .next (by decide) entry.loaded live (by simpa using cPC) ?_ ?_
    · unfold observation eventAt
      rw [cPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h3]
    refine .next (by decide) entry.loaded live (by simpa using dPC) ?_ ?_
    · unfold observation eventAt
      rw [dPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h4]
    refine .next (by decide) entry.loaded live (by simpa using ePC) ?_ ?_
    · unfold observation eventAt
      rw [ePC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h5]
    refine .next (by decide) entry.loaded live (by simpa using fPC) ?_ ?_
    · unfold observation eventAt
      rw [fPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h6]
    refine .next (by decide) written live (by simpa using gPC) ?_ ?_
    · unfold observation eventAt
      rw [gPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h7]
    refine .next (by decide) written live (by simpa using kPC) ?_ (.done _)
    · unfold observation eventAt
      rw [kPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
  · dsimp only [finalState, path, replay]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8]
    refine ⟨rfl, rfl, rfl, rfl, live, ?_, rfl, rfl⟩
    intro r keep
    cases r <;> first | rfl | simp at keep

theorem observed_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Retires base (callTrace base s) s (finalState s) :=
  (execution base s entry).1.observed

theorem actual_steps (base : Val) (s : Cpu) (entry : Entry base s) :
    Runs base path.length s (finalState s) :=
  (execution base s entry).1.retires

theorem refinement (base : Val) (s : Cpu) (entry : Entry base s) :
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rdx, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits :=
  (execution base s entry).2

end Libp2p.ConnLive.X86_64
