import Requirements.ActionShrinkX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.VarintLengthX86_64Concurrency
import Proofs.ActionShrinkReference

namespace Libp2p.ActionShrink.X86_64

open X86
open Libp2p.ShellSize.X86_64 (mov_load mov_store mov_reg return_step zero_reg32 condition_below)

def replay (s : Cpu) : List Nat → Cpu
  | [] => s
  | i :: rest => replay (step (instructions)[i]! s) rest

inductive Ready (base request action count stack : Val) : Cpu → List Nat → Prop
  | done (s : Cpu) : Ready base request action count stack s []
  | next {s : Cpu} {i : Nat} {rest : List Nat}
      (bound : i < (offsets).length) (loaded : ImageLoaded base s.mem)
      (running : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 (offsets)[i])
      (event : observation s (instructions)[i]! = eventAt base request action count stack i)
      (ready : Ready base request action count stack (step (instructions)[i]! s) rest) :
      Ready base request action count stack s (i :: rest)

theorem Ready.retires {base request action count stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base request action count stack s indices) : Runs base indices.length s (replay s indices) := by
  induction ready with
  | done => exact .refl _
  | @next s i rest bound loaded running pc _ _ ih =>
    exact .step running (fetch_site base s i bound loaded pc) ih

theorem Ready.observed {base request action count stack : Val} {s : Cpu} {indices : List Nat}
    (ready : Ready base request action count stack s indices) :
    Retires base (indices.map (eventAt base request action count stack)) s (replay s indices) := by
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

def subtract (s : Cpu) (dst src : GPR) : Cpu :=
  let v := s.regs.get dst
  let w := s.regs.get src
  ((s.setFlags (Flags.sub .q v w s.flags)).setReg .q dst (v - w)).setRip (s.rip + 3)

theorem subtract_step (s : Cpu) (dst src : GPR) (running : s.ms = none) :
    step ⟨.bin .sub .q (.reg dst) (.reg src), 3⟩ s = subtract s dst src := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Flags.subResult, subtract]

theorem outside (mem : Mem) (p a value : Val) (apart : ¬ InBytes a p 8) :
    (mem.writeSize .q p value).read a = mem.read a := by
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  exact fun i inside equality => apart ⟨⟨i, inside⟩, equality⟩

theorem writes_outside (s : Cpu) (a : Val) (apart : ¬ StateByte s a) :
    (referenceMemory s).read a = s.mem.read a := by
  exact (outside _ _ _ _ (fun h => apart (.inr h))).trans
    (outside _ _ _ _ (fun h => apart (.inl h)))

set_option maxHeartbeats 1000000 in
private theorem preserve_code (base : Val) (s : Cpu) (entry : Entry base s)
    (second : Bool) : ImageLoaded base (if second then referenceMemory s else sizeMemory s) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have apart : ¬ StateByte s (base + BitVec.ofNat 64 i) := by
    intro state
    exact (entry.stateOwned _ state).1 ⟨⟨i, List.mem_range.mp member⟩, rfl⟩
  cases second
  · change UInt8.ofBitVec ((sizeMemory s).read (base + BitVec.ofNat 64 i)) = _
    unfold sizeMemory
    exact congrArg UInt8.ofBitVec (outside s.mem s.regs.rsi (base + BitVec.ofNat 64 i)
      (reference (fields s)).size (fun h => apart (.inl h)))
  · exact congrArg UInt8.ofBitVec (writes_outside s _ apart)

private theorem preserve_return (base : Val) (s : Cpu) (entry : Entry base s) :
    (referenceMemory s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  apply writes_outside
  intro state
  exact (entry.stateOwned _ state).2.2 ⟨⟨i, inside⟩, rfl⟩

def finalState (s : Cpu) : Cpu := replay s path

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
set_option maxHeartbeats 5000000 in
theorem execution (base : Val) (s : Cpu) (entry : Entry base s) :
    Ready base s.regs.rdi s.regs.rsi s.regs.rdx s.regs.rsp s path ∧
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .rcx, .r8, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits := by
  let h := fields s
  let a := (s.setReg .q .r8 h.requested).setRip (s.rip + 3)
  let b := (a.setReg .q .rax h.size).setRip (a.rip + 3)
  let c := (b.setReg .q .rcx h.count).setRip (b.rip + 3)
  let d := subtract c .rax .r8
  let e := subtract d .rcx .rax
  let f := ({e with mem := sizeMemory s}).setRip (e.rip + 3)
  let g := ({f with mem := referenceMemory s}).setRip (f.rip + 3)
  let z := ((g.undefBit.2.setFlags (Flags.logic .d 0 g.undefBit.1 g.flags)).setReg .d .rax 0).setRip (g.rip + 2)
  have live := entry.running
  have add0 (v : Val) : v + (0 : Val) = v := BitVec.add_zero v
  have h0 : step instructions[0]! s = a := by
    change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 0}), 3⟩ s = _
    rw [mov_load s .r8 .rdi 0 3 live, add0]
    rfl
  have h1 : step instructions[1]! a = b := by
    change step ⟨.mov .q (.reg .rax) (.mem {base := some .rsi, disp := 0}), 3⟩ a = _
    rw [mov_load a .rax .rsi 0 3 live, add0]
    rfl
  have h2 : step instructions[2]! b = c := by
    change step ⟨.mov .q (.reg .rcx) (.mem {base := some .rdx, disp := 0}), 3⟩ b = _
    rw [mov_load b .rcx .rdx 0 3 live, add0]
    rfl
  have h3 : step instructions[3]! c = d := subtract_step c .rax .r8 live
  have h4 : step instructions[4]! d = e := subtract_step d .rcx .rax live
  have h5 : step instructions[5]! e = f := by
    change step ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .r8), 3⟩ e = _
    rw [mov_store e .r8 .rsi 0 3 live, add0]
    rfl
  have h6 : step instructions[6]! f = g := by
    change step ⟨.mov .q (.mem {base := some .rdx, disp := 0}) (.reg .rcx), 3⟩ f = _
    rw [mov_store f .rcx .rdx 0 3 live, add0,
      show f.regs.get .rcx = h.count - (h.size - h.requested) from rfl, reference_count]
    rfl
  have h7 : step instructions[7]! g = z := zero_reg32 g .rax 2 live
  have stack : z.mem.readSize .q z.regs.rsp = s.mem.readSize .q s.regs.rsp := preserve_return base s entry
  have h8 : step instructions[8]! z =
      ((z.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)) := by
    change step ⟨.ret, 1⟩ z = _
    rw [return_step z live (by rw [show z.regs.get .rsp = z.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
    rw [show z.regs.get .rsp = z.regs.rsp from rfl, stack]
    rfl
  have pc := entry.pc
  have aPC : a.rip = base + 3 := by
    change s.rip + 3 = _
    rw [pc]
  have bPC : b.rip = base + 6 := by
    change a.rip + 3 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.rip = base + 9 := by
    change b.rip + 3 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have dPC : d.rip = base + 12 := by
    change c.rip + 3 = _
    rw [cPC, BitVec.add_assoc]
    rfl
  have ePC : e.rip = base + 15 := by
    change d.rip + 3 = _
    rw [dPC, BitVec.add_assoc]
    rfl
  have fPC : f.rip = base + 18 := by
    change e.rip + 3 = _
    rw [ePC, BitVec.add_assoc]
    rfl
  have gPC : g.rip = base + 21 := by
    change f.rip + 3 = _
    rw [fPC, BitVec.add_assoc]
    rfl
  have zPC : z.rip = base + 23 := by
    change g.rip + 2 = _
    rw [gPC, BitVec.add_assoc]
    rfl
  have low := preserve_code base s entry false
  have high := preserve_code base s entry true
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
    refine .next (by decide) low live (by simpa using fPC) ?_ ?_
    · unfold observation eventAt
      rw [fPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h6]
    refine .next (by decide) high live (by simpa using gPC) ?_ ?_
    · unfold observation eventAt
      rw [gPC]
      simp [instructions, offsets, sites, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h7]
    refine .next (by decide) high live (by simpa using zPC) ?_ (.done _)
    · unfold observation eventAt
      rw [zPC]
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
      (∀ r : GPR, r ∉ ([.rax, .rcx, .r8, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits :=
  (execution base s entry).2

end Libp2p.ActionShrink.X86_64
