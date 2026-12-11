import Requirements.RoomX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.VarintLengthX86_64Concurrency
import Proofs.RoomReference

namespace Libp2p.Room.X86_64

open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store mov_reg return_step zero_reg32 condition_below)

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay (step (instructions)[i]! s) rest

inductive Ready (base input reserve output stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready base input reserve output stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < (offsets).length) (loaded : ImageLoaded base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i])
      (event : observation s (instructions)[i]! = eventAt base input reserve output stack i)
      (ready : Ready base input reserve output stack (step (instructions)[i]! s) rest) :
      Ready base input reserve output stack s (i :: rest)

theorem Ready.retires {base input reserve output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base input reserve output stack s indices) : Runs base indices.length s (replay s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site base s i bound loaded pc) ih

theorem Ready.observed {base input reserve output stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base input reserve output stack s indices) :
    Retires base (indices.map (eventAt base input reserve output stack)) s (replay s indices) := by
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

def subtract (s : Cpu) (v : Val) (width : Val) : Cpu :=
  ((s.setFlags (Flags.sub .q s.regs.rax v s.flags)).setReg .q .rax (s.regs.rax - v)).setRip (s.rip + width)

set_option linter.unusedSimpArgs false in
theorem subtract_step (s : Cpu) (disp : Val) (running : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (fromHeader disp), 4⟩ s =
      subtract s (s.mem.readSize .q (s.regs.rdi + disp)) 4 := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Regs.get, Flags.subResult,
    Value.trunc_q, fromHeader, subtract]

set_option linter.unusedSimpArgs false in
theorem subtract_header_step (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) (.imm 24), 4⟩ s = subtract s 24 4 := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Regs.get, Flags.subResult, Value.trunc_q, subtract]

set_option linter.unusedSimpArgs false in
theorem subtract_reserve_step (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .sub .q (.reg .rax) fromReserve, 3⟩ s =
      subtract s (s.mem.readSize .q s.regs.rsi) 3 := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.readMem, Cpu.getReg, Ea.addr, Ea.offset, Regs.get, Flags.subResult,
    Value.trunc_q, fromReserve, subtract]

set_option linter.unusedSimpArgs false in
theorem clamp_step (s : Cpu) (running : s.ms = none) :
    step ⟨.cmov .b .q .rax (.reg .rcx), 4⟩ s =
      (s.setReg .q .rax (if Cc.eval .b s.flags then s.regs.rcx else s.regs.rax)).setRip (s.rip + 4) := by
  cases choice : Cc.eval .b s.flags <;> simp [step, Cpu.stopped, running, choice, Op.lockIllegal,
    Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, Value.trunc_q, Value.writeView, Regs.get]

set_option linter.unusedSimpArgs false in
theorem clamp_subtraction (s : Cpu) (y width : Val) (zero : s.regs.rcx = 0) (running : s.ms = none) :
    step ⟨.cmov .b .q .rax (.reg .rcx), 4⟩ (subtract s y width) =
      ((subtract s y width).setReg .q .rax (saturatingSub s.regs.rax y)).setRip
        ((subtract s y width).rip + 4) := by
  rw [clamp_step (subtract s y width) (by exact running)]
  have flags : (subtract s y width).flags = Flags.sub .q s.regs.rax y s.flags := rfl
  rw [flags, condition_below]
  simp only [show (subtract s y width).regs.rcx = s.regs.rcx from rfl, zero,
    show (subtract s y width).regs.rax = s.regs.rax - y from rfl,
    decide_eq_true_eq, ← BitVec.lt_def, saturatingSub]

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
  exact (entry.outputOwned ⟨j, jInside⟩).2.2.2 ⟨⟨i, inside⟩, hit.symm⟩

def finalState (s : Cpu) : Cpu := replay s path

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
set_option maxHeartbeats 1200000 in
theorem execution (base : Val) (s : Cpu) (entry : Entry base s) :
    Ready base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp s path ∧
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits := by
  let h := sizing s
  let a := ((s.undefBit.2.setFlags (Flags.logic .d 0 s.undefBit.1 s.flags)).setReg .d .rcx 0).setRip (s.rip + 2)
  let b := (a.setReg .q .rax h.size).setRip (a.rip + 3)
  let c := subtract b 24 4
  let remain := saturatingSub h.size 24
  let d := (c.setReg .q .rax remain).setRip (c.rip + 4)
  let e := subtract d h.count 4
  let available := saturatingSub remain h.count
  let f := (e.setReg .q .rax available).setRip (e.rip + 4)
  let g := subtract f h.reserve 3
  let j := (g.setReg .q .rax (reference h)).setRip (g.rip + 4)
  let k := ({j with mem := referenceMemory s}).setRip (j.rip + 3)
  let m := (k.setReg .q .rax 0).setRip (k.rip + 3)
  let n := (m.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)
  have live := entry.running
  have pc := entry.pc
  have h0 : step instructions[0]! s = a := zero_reg32 s .rcx 2 live
  have h1 : step instructions[1]! a = b := by
    change step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 0}), 3⟩ a = _
    rw [mov_load a .rax .rdi 0 3 live]
    simp [a, b, h, sizing] <;> rfl
  have h2 : step instructions[2]! b = c := subtract_header_step b live
  have h3 : step instructions[3]! c = d := clamp_subtraction b 24 4 rfl live
  have h4 : step instructions[4]! d = e := subtract_step d 16 live
  have h5 : step instructions[5]! e = f := clamp_subtraction d h.count 4 rfl live
  have h6 : step instructions[6]! f = g := subtract_reserve_step f live
  have h7 : step instructions[7]! g = j := by
    change step ⟨.cmov .b .q .rax (.reg .rcx), 4⟩ (subtract f h.reserve 3) = _
    rw [clamp_subtraction f h.reserve 3 rfl live]
    change (g.setReg .q .rax (saturatingSub available h.reserve)).setRip (g.rip + 4) = _
    rw [saturatingSub_room h]
  have h8 : step instructions[8]! j = k := by
    change step ⟨.mov .q (.mem {base := some .rdx, disp := 0}) (.reg .rax), 3⟩ j = _
    rw [mov_store j .rax .rdx 0 3 live]
    have p : j.regs.get .rdx = s.regs.rdx := rfl
    have value : j.regs.get .rax = reference h := rfl
    rw [p, value]
    have add0 : s.regs.rdx + (0 : Val) = s.regs.rdx := BitVec.add_zero _
    rw [add0]
    rfl
  have h9 : step instructions[9]! k = m := mov_reg k .rax .rcx 3 live
  have stack : m.mem.readSize .q m.regs.rsp = s.mem.readSize .q s.regs.rsp := preserve_return base s entry
  have h10 : step instructions[10]! m = n := by
    change step ⟨.ret, 1⟩ m = _
    rw [return_step m live (by rw [show m.regs.get .rsp = m.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
    rw [show m.regs.get .rsp = m.regs.rsp from rfl, stack]
    rfl
  have aPC : a.rip = base + 2 := by
    change s.rip + 2 = _
    rw [pc]
  have bPC : b.rip = base + 5 := by
    change a.rip + 3 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.rip = base + 9 := by
    change b.rip + 4 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have dPC : d.rip = base + 13 := by
    change c.rip + 4 = _
    rw [cPC, BitVec.add_assoc]
    rfl
  have ePC : e.rip = base + 17 := by
    change d.rip + 4 = _
    rw [dPC, BitVec.add_assoc]
    rfl
  have fPC : f.rip = base + 21 := by
    change e.rip + 4 = _
    rw [ePC, BitVec.add_assoc]
    rfl
  have gPC : g.rip = base + 24 := by
    change f.rip + 3 = _
    rw [fPC, BitVec.add_assoc]
    rfl
  have jPC : j.rip = base + 28 := by
    change g.rip + 4 = _
    rw [gPC, BitVec.add_assoc]
    rfl
  have kPC : k.rip = base + 31 := by
    change j.rip + 3 = _
    rw [jPC, BitVec.add_assoc]
    rfl
  have mPC : m.rip = base + 34 := by
    change k.rip + 3 = _
    rw [kPC, BitVec.add_assoc]
    rfl
  have written := preserve_code base s entry
  constructor
  · unfold path
    refine .next (by decide) entry.loaded live (by change s.rip = base + 0#64; simpa using pc) ?_ ?_
    · unfold observation eventAt
      rw [pc]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h0]
    refine .next (by decide) entry.loaded live (by simpa using aPC) ?_ ?_
    · unfold observation eventAt
      rw [aPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h1]
    refine .next (by decide) entry.loaded live (by simpa using bPC) ?_ ?_
    · unfold observation eventAt
      rw [bPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h2]
    refine .next (by decide) entry.loaded live (by simpa using cPC) ?_ ?_
    · unfold observation eventAt
      rw [cPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h3]
    refine .next (by decide) entry.loaded live (by simpa using dPC) ?_ ?_
    · unfold observation eventAt
      rw [dPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h4]
    refine .next (by decide) entry.loaded live (by simpa using ePC) ?_ ?_
    · unfold observation eventAt
      rw [ePC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h5]
    refine .next (by decide) entry.loaded live (by simpa using fPC) ?_ ?_
    · unfold observation eventAt
      rw [fPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h6]
    refine .next (by decide) entry.loaded live (by simpa using gPC) ?_ ?_
    · unfold observation eventAt
      rw [gPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h7]
    refine .next (by decide) entry.loaded live (by simpa using jPC) ?_ ?_
    · unfold observation eventAt
      rw [jPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h8]
    refine .next (by decide) written live (by simpa using kPC) ?_ ?_
    · unfold observation eventAt
      rw [kPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h9]
    refine .next (by decide) written live (by simpa using mPC) ?_ (.done _)
    · unfold observation eventAt
      rw [mPC]
      simp [instructions, offsets, sites, fromHeader, fromReserve, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
  · dsimp only [finalState, path, replay]
    rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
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
      (∀ r : GPR, r ∉ ([.rax, .rcx, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits :=
  (execution base s entry).2

end Libp2p.Room.X86_64
