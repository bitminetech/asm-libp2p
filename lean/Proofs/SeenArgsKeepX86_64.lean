import Requirements.SeenArgsKeepX86_64
import Proofs.ShellSizeX86_64Steps
import Proofs.VarintLengthX86_64Concurrency
import Proofs.SeenArgsKeepReference

namespace Libp2p.SeenArgsKeep.X86_64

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

def doubleCapacity (s : Cpu) : Cpu :=
  ((s.setFlags (Flags.add .q s.regs.r8 s.regs.r8 s.flags)).setReg .q .r8
    (s.regs.r8 + s.regs.r8)).setRip (s.rip + 3)

theorem double_step (s : Cpu) (running : s.ms = none) :
    step ⟨.bin .add .q (.reg .r8) (.reg .r8), 3⟩ s = doubleCapacity s := by
  simp [step, Cpu.stopped, running, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.writeOperand, Cpu.getReg, Flags.addResult, Regs.get, doubleCapacity]

theorem outside (s : Cpu) (mem : Mem) (a : Val) (value : Val) (half : Fin 2)
    (apart : ¬ InBytes a s.regs.rsi 16) :
    (mem.writeSize .q (s.regs.rsi + BitVec.ofNat 64 (8 * half.val)) value).read a = mem.read a := by
  rw [Mem.writeSize, Size.bytes, writeN_outside _ _ _ _ 8]
  intro j jInside hit
  exact apart ⟨⟨8 * half.val + j, by have := half.isLt; omega⟩,
    by simpa [BitVec.ofNat_add, BitVec.add_assoc] using hit⟩

private theorem preserve_code (base : Val) (s : Cpu) (entry : Entry base s)
    (second : Bool) : ImageLoaded base (if second then referenceMemory s else offsetMemory s) := by
  unfold ImageLoaded at *
  rw [← entry.loaded]
  unfold memoryImage
  apply List.map_congr_left
  intro i member
  have apart : ¬ InBytes (base + BitVec.ofNat 64 i) s.regs.rsi 16 := by
    rintro ⟨j, hit⟩
    exact (entry.outputOwned j).1 ⟨⟨i, List.mem_range.mp member⟩, hit.symm⟩
  have low : (offsetMemory s).read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i) := by
    simpa [offsetMemory] using outside s s.mem _ (reference (header s)).indexOffset 0 apart
  cases second
  · exact congrArg UInt8.ofBitVec low
  · have high := outside s (offsetMemory s) _ (reference (header s)).slots 1 apart
    simpa [referenceMemory] using congrArg UInt8.ofBitVec (high.trans low)

private theorem preserve_return (base : Val) (s : Cpu) (entry : Entry base s) :
    (referenceMemory s).readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
  apply may_readN
  intro i inside
  have apart : ¬ InBytes (s.regs.rsp + BitVec.ofNat 64 i) s.regs.rsi 16 := by
    rintro ⟨j, hit⟩
    exact (entry.outputOwned j).2.2 ⟨⟨i, inside⟩, hit.symm⟩
  have low := outside s s.mem _ (reference (header s)).indexOffset 0 apart
  have high := outside s (offsetMemory s) _ (reference (header s)).slots 1 apart
  simpa [referenceMemory, offsetMemory] using high.trans (by simpa using low)

def finalState (s : Cpu) : Cpu := replay s path

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySimpa false in
set_option maxHeartbeats 5000000 in
theorem execution (base : Val) (s : Cpu) (entry : Entry base s) :
    Ready base s.regs.rdi s.regs.rsi s.regs.rsp s path ∧
    let f := finalState s
    f.regs.rax = 0 ∧ f.mem = referenceMemory s ∧ f.rip = s.mem.readSize .q s.regs.rsp ∧
      f.regs.rsp = s.regs.rsp + 8 ∧ f.ms = none ∧
      (∀ r : GPR, r ∉ ([.rax, .r8, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits := by
  let h := header s
  let a := (s.setReg .q .rax h.indexOffset).setRip (s.rip + 4)
  let b := (a.setReg .q .r8 h.capacity).setRip (a.rip + 3)
  let c := doubleCapacity b
  let d := ({c with mem := offsetMemory s}).setRip (c.rip + 3)
  let e := ({d with mem := referenceMemory s}).setRip (d.rip + 4)
  let f := ((e.undefBit.2.setFlags (Flags.logic .d 0 e.undefBit.1 e.flags)).setReg .d .rax 0).setRip (e.rip + 2)
  have live := entry.running
  have h0 : step instructions[0]! s = a := mov_load s .rax .rdi 8 4 live
  have h1 : step instructions[1]! a = b := by
    change step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 0}), 3⟩ a = _
    rw [mov_load a .r8 .rdi 0 3 live]
    simp [a, b, h, header] <;> rfl
  have h2 : step instructions[2]! b = c := double_step b live
  have h3 : step instructions[3]! c = d := by
    change step ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rax), 3⟩ c = _
    rw [mov_store c .rax .rsi 0 3 live]
    simp only [show c.regs.get .rsi = s.regs.rsi from rfl, show s.regs.rsi + (0 : Val) = s.regs.rsi from BitVec.add_zero _]
    rfl
  have h4 : step instructions[4]! d = e := by
    change step ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .r8), 4⟩ d = _
    rw [mov_store d .r8 .rsi 8 4 live, show d.regs.get .r8 = h.capacity + h.capacity from rfl,
      ← reference_slots h]
    rfl
  have h5 : step instructions[5]! e = f := zero_reg32 e .rax 2 live
  have stack : f.mem.readSize .q f.regs.rsp = s.mem.readSize .q s.regs.rsp := preserve_return base s entry
  have h6 : step instructions[6]! f =
      ((f.setReg .q .rsp (s.regs.rsp + 8)).setRip (s.mem.readSize .q s.regs.rsp)) := by
    change step ⟨.ret, 1⟩ f = _
    rw [return_step f live (by rw [show f.regs.get .rsp = f.regs.rsp from rfl, stack]; exact entry.returnCanonical)]
    rw [show f.regs.get .rsp = f.regs.rsp from rfl, stack]
    rfl
  have pc := entry.pc
  have aPC : a.rip = base + 4 := by
    change s.rip + 4 = _
    rw [pc]
  have bPC : b.rip = base + 7 := by
    change a.rip + 3 = _
    rw [aPC, BitVec.add_assoc]
    rfl
  have cPC : c.rip = base + 10 := by
    change b.rip + 3 = _
    rw [bPC, BitVec.add_assoc]
    rfl
  have dPC : d.rip = base + 13 := by
    change c.rip + 3 = _
    rw [cPC, BitVec.add_assoc]
    rfl
  have ePC : e.rip = base + 17 := by
    change d.rip + 4 = _
    rw [dPC, BitVec.add_assoc]
    rfl
  have fPC : f.rip = base + 19 := by
    change e.rip + 2 = _
    rw [ePC, BitVec.add_assoc]
    rfl
  have low := preserve_code base s entry false
  have high := preserve_code base s entry true
  constructor
  · unfold path
    refine .next (by decide) entry.loaded live (by change s.rip = base + 0#64; simpa using pc) ?_ ?_
    · unfold observation eventAt
      rw [pc]
      simp [instructions, offsets, sites, fromHeader, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h0]
    refine .next (by decide) entry.loaded live (by simpa using aPC) ?_ ?_
    · unfold observation eventAt
      rw [aPC]
      simp [instructions, offsets, sites, fromHeader, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h1]
    refine .next (by decide) entry.loaded live (by simpa using bPC) ?_ ?_
    · unfold observation eventAt
      rw [bPC]
      simp [instructions, offsets, sites, fromHeader, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h2]
    refine .next (by decide) entry.loaded live (by simpa using cPC) ?_ ?_
    · unfold observation eventAt
      rw [cPC]
      simp [instructions, offsets, sites, fromHeader, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h3]
    refine .next (by decide) low live (by simpa using dPC) ?_ ?_
    · unfold observation eventAt
      rw [dPC]
      simp [instructions, offsets, sites, fromHeader, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h4]
    refine .next (by decide) high live (by simpa using ePC) ?_ ?_
    · unfold observation eventAt
      rw [ePC]
      simp [instructions, offsets, sites, fromHeader, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
    rw [h5]
    refine .next (by decide) high live (by simpa using fPC) ?_ (.done _)
    · unfold observation eventAt
      rw [fPC]
      simp [instructions, offsets, sites, fromHeader, YamuxHeader.X86_64.candidateDataAccess,
        YamuxHeader.X86_64.operandAccess, Ea.addr, Ea.offset] <;> rfl
  · dsimp only [finalState, path, replay]
    rw [h0, h1, h2, h3, h4, h5, h6]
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
      (∀ r : GPR, r ∉ ([.rax, .r8, .rsp] : List GPR) → f.regs.get r = s.regs.get r) ∧
      ambient f = ambient s ∧ f.oracle.bits = s.oracle.bits :=
  (execution base s entry).2

end Libp2p.SeenArgsKeep.X86_64
