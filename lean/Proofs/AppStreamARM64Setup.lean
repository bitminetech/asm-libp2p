import Proofs.AppStreamARM64Frame

namespace Libp2p.AppStream.ARM64

open Arm64
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)
open MplexHeader.ARM64.Memory (Agree write64_canRead)
open VarintLength.ARM64 (write8_allPerm)
open Slot.ARM64 (x2)

set_option maxHeartbeats 320000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable [placement : Placement] [streamPlacement : Stream.ARM64.Placement]

def savedFrame (s : State) (regs : RegFile) (pc : Val) : State :=
  { s with
    sp := frame s
    mem := afterSave s
    regs := regs
    pc := pc }

def setup1 (base : Val) (s : State) (m : Memory) : State :=
  { s with sp := frame s, mem := m, pc := site base 1 }

def withFP (s : State) (pc : Val) : State :=
  { s with regs := s.regs.write 29#5 s.sp, pc := pc }

def setup2 (base : Val) (s : State) (m : Memory) : State :=
  { s with sp := frame s, mem := m, pc := site base 2, regs := s.regs.write 29#5 (frame s) }

def setup3 (base : Val) (s : State) : State :=
  { s with sp := frame s, mem := prefixMemory s, pc := site base 3, regs := s.regs.write 29#5 (frame s) }

def setup4 (base : Val) (s : State) : State :=
  { s with sp := frame s, mem := prefixMemory s, pc := site base 4, regs := (s.regs.write 29#5 (frame s)).write 2#5 (callOutput s) }

theorem siteNext (base : Val) (i : Nat) : site base i + 4#64 = site base (i + 1) := by
  rw [site, site, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem openStack (base : Val) (s : State) (pc : s.pc = base)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (frame s) 8 = true)
    (w1 : s.mem.canWrite (frame s + 8) 8 = true) :
    (program base).evalInst instructions[0]! s = setup1 base s (afterSave s) := by
  have step := Stream.ARM64.initial_spill base s aligned w0 w1
  have shape (p : State) (m : Memory) (sp : Val) :
      ((p.setMem m).writeReg64 .sp sp).advancePC = {p with mem := m, sp := sp, pc := p.pc + 4#64} := by
    cases p
    rfl
  have advance : s.pc + 4#64 = site base 1 := by rw [pc]; rfl
  have same : (program base).evalInst instructions[0]! s =
      (Stream.ARM64.program base).evalInst Stream.ARM64.instructions[0]! s := by
    have here : instructions[0]! = .stp .W64 .x29 .lr (.PreIndex .sp (-48)) := rfl
    have there : Stream.ARM64.instructions[0]! = .stp .W64 .x29 .lr (.PreIndex .sp (-48)) := rfl
    simp only [here, there, Program.evalInst, program, Stream.ARM64.program, Program.ofWords]
  have next : ((s.setMem (afterSave s)).writeReg64 .sp (frame s)).advancePC = setup1 base s (afterSave s) :=
    (shape s (afterSave s) (frame s)).trans
      (congrArg (fun p => {s with mem := afterSave s, sp := frame s, pc := p}) advance)
  exact same.trans (step.trans next)

private theorem setFramePointer (p : Program) (s : State) :
    p.evalInst (.addSubImm .W64 .ADD .x29 .sp 0 false) s =
      { s with regs := s.regs.write 29#5 s.sp, pc := s.pc + 4#64 } := by
  change ((s.writeReg64 .x29 (evalAddSub .W64 .ADD s.sp 0 none).1).advancePC) = _
  have noChange (a : Val) : (evalAddSub .W64 .ADD a 0 none).1 = a := by
    simp [evalAddSub, AddWithCarry64, BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
  rw [noChange]
  rfl

theorem saveFP (base : Val) (p : State) (pc : p.pc = site base 1) :
    (program base).evalInst instructions[1]! p = withFP p (site base 2) := by
  have instr : instructions[1]! = .addSubImm .W64 .ADD .x29 .sp 0 false := rfl
  rw [instr, setFramePointer, pc, siteNext]
  rfl

theorem saveArguments (base : Val) (s : State) (aligned : (setup2 base s (afterSave s)).spAligned = true)
    (w0 : (afterSave s).canWrite (frame s + 16) 8 = true)
    (w1 : (afterSave s).canWrite (frame s + 24) 8 = true) :
    (program base).evalInst instructions[2]! (setup2 base s (afterSave s)) = setup3 base s := by
  let mid := setup2 base s (afterSave s)
  have alignment : mid.spAligned = true := aligned
  have addr₁ : evalAddrMode mid (.Offset .sp 16) = (frame s + 16, none) := rfl
  have addr₂ : frame s + 16#64 + 8#64 = frame s + 24#64 := by rw [BitVec.add_assoc]; rfl
  have grant₁ : mid.mem.canWrite (frame s + 16) 8 = true := w0
  have grant₂ : mid.mem.canWrite (frame s + 16 + 8#64) 8 = true := by
    rw [show frame s + 16 + 8#64 = frame s + 24 by rw [BitVec.add_assoc]; rfl]
    exact w1
  have value₁ : mid.readReg64 .x0 = node s := rfl
  have value₂ : mid.readReg64 x2 = output s := rfl
  change (program base).evalInst (.stp .W64 .x0 x2 (.Offset .sp 16)) mid = _
  simp only [Program.evalInst, execInstWithSvc, execStp, checkAddrSPAligned, AddrMode.baseReg,
    checkRegSPAligned, alignment, addr₁, addr₂, MemWidth.bytes, grant₁, grant₂,
    value₁, value₂, Memory.writeSized, Bool.not_true, Bool.and_self, if_false]
  have shape (p : State) (m : Memory) :
      (p.setMem m).advancePC = (p.setMem m).setPC (p.pc + 4#64) := by cases p; rfl
  have m : ((mid.mem.write64 (frame s + 16) (node s)).write64 (frame s + 24) (output s)) =
      prefixMemory s := rfl
  simp only [Bool.false_eq_true, if_false]
  rw [show frame s + 16 + 8#64 = frame s + 24 by rw [BitVec.add_assoc]; rfl]
  rw [shape, m]
  have current : mid.pc = site base 2 := by simp only [mid, setup2, withFP]
  have advance : mid.pc + 4#64 = site base 3 := current ▸ siteNext base 2
  rw [advance]
  rfl

private theorem passOutputEffect (base : Val) (p : State) :
    (program base).evalInst (.addSubImm .W64 .ADD x2 .sp 32 false) p =
      Handle.ARM64.write p x2 (p.sp + 32) := by
    simp only [Handle.ARM64.write, Program.evalInst, execInstWithSvc, execAddSubImm,
      State.readReg, State.writeReg, evalAddSub, AddWithCarry64, Bool.false_eq_true, if_false]
    rw [BitVec.zero_add]
    change (p.writeReg64 x2 ((BitVec.zeroExtend 65 32#64 + BitVec.zeroExtend 65 p.sp).setWidth 64)).advancePC = _
    rw [BitVec.setWidth_add _ _ (by decide)]
    rw [BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65), BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 65)]
    have strip (v : Val) : v.setWidth 64 = v := BitVec.setWidth_eq v
    rw [strip, strip, BitVec.add_comm 32#64 p.sp]
    rfl

theorem passOutput (base : Val) (s : State) :
    (program base).evalInst instructions[3]! (setup3 base s) = setup4 base s := by
  have opcode : instructions[3]! = .addSubImm .W64 .ADD x2 .sp 32 false := rfl
  rw [opcode, passOutputEffect]
  have shape (p : State) (v : Val) : Handle.ARM64.write p x2 v =
      {p with regs := p.regs.write 2#5 v, pc := p.pc + 4#64} := by
    cases p
    rfl
  rw [shape]
  have advance : (setup3 base s).pc + 4#64 = site base 4 := siteNext base 3
  exact congrArg (fun pc => {setup3 base s with
    regs := (setup3 base s).regs.write 2#5 ((setup3 base s).sp + 32), pc := pc}) advance

theorem enterStream (base : Val) (s : State) :
    (program base).evalInst instructions[4]! (setup4 base s) = invoke base s := by
  change ((setup4 base s).writeReg64 .lr (site base 4 + 4#64)).setPC
    (site base 4 + callDelta) = _
  have next : site base 4 + 4#64 = site base 5 := by
    simp only [site, BitVec.add_assoc]
    rfl
  rw [call_target, next]
  have shape (p : State) (lr pc : Val) : (p.writeReg64 .lr lr).setPC pc =
      {p with regs := p.regs.write 30#5 lr, pc := pc} := by
    cases p
    rfl
  rw [shape]
  simp only [setup4, invoke]

theorem twoStores (m : Memory) (p q : Val) (v u : Val) (a : Val) (n : Nat) :
    ((m.write64 p v).write64 q u).canWrite a n = m.canWrite a n := by
  simp only [Memory.write64, Memory.canWrite, write8_allPerm]

theorem pairGrant (s : State) (p q : Val)
    (w0 : s.mem.canWrite p 8 = true) (w1 : s.mem.canWrite q 8 = true)
    {inst : Instr} (ops : (observed s inst).2 = [(p, 8, true), (q, 8, true)])
    (sp : s.spAligned = true) : granted s inst := by
  refine ⟨?_, ?_⟩
  · intro a n w member
    rw [ops] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  · cases inst <;> try trivial
    all_goals split <;> first | trivial | exact fun _ => sp

private theorem fiveRetires {base : Val} {a b c d e f : State}
    {u v w x y : Access} (s0 : Step base a b u) (s1 : Step base b c v)
    (s2 : Step base c d w) (s3 : Step base d e x) (s4 : Step base e f y) :
    Retires base [u, v, w, x, y] a f :=
  .next s0 (.next s1 (.next s2 (.next s3 (.next s4 (.done _)))))

private theorem quiet (p : State) (inst : Instr) (noData : (observed p inst).2 = [])
    (extra : (granted p inst) = ((∀ a n w, (a, n, w) ∈ (observed p inst).2 →
      (if w then p.mem.canWrite a n else p.mem.canRead a n) = true) ∧ True)) :
    granted p inst := by
  rw [extra]
  refine ⟨?_, trivial⟩
  intro a n w member
  rw [noData] at member
  exact (List.not_mem_nil (a := (a, n, w)) member).elim

private theorem fixedStep {base : Val} {s t : State} {e : Access} (i : Fin 19)
    (inst : Instr) (opcode : instructions[i.val]! = inst)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (atSite : s.pc = site base i) (permit : granted s inst)
    (effect : (program base).evalInst inst s = t)
    (seen : observed s inst = e) : Step base s t e := by
  subst inst
  exact setupRetire i image running atSite permit effect seen

theorem firstStep {base : Val} {s : State} {extent : Nat} {g : Geometry} (e : Entry base s extent g) :
    Step base s (setup1 base s (afterSave s))
      (site base 0, [(frame s, 8, true), (frame s + 8, 8, true)]) := by
  have a0 := (sp_alignment s).mpr e.alignedStack
  have w0 : s.mem.canWrite (frame s) 8 = true := by simpa only [frame_delta] using e.stackWrite 6
  have w1 : s.mem.canWrite (frame s + 8) 8 = true := by
    simpa only [frame_delta, BitVec.add_assoc] using e.stackWrite 7
  have pc0 : s.pc = site base 0 := by
    rw [e.entryPC]
    exact (BitVec.add_zero _).symm
  have o0 : observed s instructions[0]! =
      (site base 0, [(frame s, 8, true), (frame s + 8, 8, true)]) := by
    simp only [observed, Stream.ARM64.observed, instructions, List.getElem!_cons_zero, evalAddrMode,
      State.readReg64, frame, Stream.ARM64.frame, pc0]
    rfl
  exact setupRetire 0 e.image e.running pc0
      (pairGrant s _ _ w0 w1 (congrArg Prod.snd o0) a0) (openStack base s e.entryPC a0 w0 w1) o0

private theorem quietStep1 {base : Val} {p q : State} (image : HasImage base p.mem)
    (pc : p.pc = site base 1) (run : p.status = .Running)
    (effect : (program base).evalInst instructions[1]! p = q) :
    Step base p q (site base 1, []) := by
  have seen : observed p instructions[1]! = (site base 1, []) := by
    change (p.pc, []) = _
    rw [pc]
  refine setupRetire 1 image run pc (quiet p instructions[1]! (congrArg Prod.snd seen) rfl) effect seen

private theorem secondOn {base : Val} (p : State) (image : HasImage base p.mem)
    (pc : p.pc = site base 1) (live : p.status = .Running) :
    Step base p (withFP p (site base 2)) (site base 1, []) :=
  quietStep1 (base := base) (p := p) (q := withFP p (site base 2))
    image pc live (saveFP base p pc)

theorem secondStep {base : Val} {s : State} {extent : Nat} {g : Geometry} (e : Entry base s extent g) :
    Step base (setup1 base s (afterSave s)) (setup2 base s (afterSave s)) (site base 1, []) :=
  by
    have helper (m : Memory) (img : HasImage base m) :
        Step base (setup1 base s m) (setup2 base s m) (site base 1, []) := by
      let q := { s with sp := frame s, mem := m, pc := site base 1 }
      have step := secondOn (base := base) q img rfl e.running
      simpa only [q, withFP, setup1, setup2] using step
    exact helper _ (appImageAgree e.image (saveAgree s (appFrameApart e.appFrame)))

private theorem spillStep {base : Val} {p q : State} {sp : Val} (image : HasImage base p.mem)
    (pc : p.pc = site base 2) (run : p.status = .Running) (stack : p.sp = sp)
    (align : p.spAligned = true) (w0 : p.mem.canWrite (sp + 16) 8 = true)
    (w1 : p.mem.canWrite (sp + 24) 8 = true)
    (effect : (program base).evalInst instructions[2]! p = q) :
    Step base p q (site base 2, [(sp + 16, 8, true), (sp + 24, 8, true)]) := by
  have seen : observed p instructions[2]! =
      (site base 2, [(sp + 16, 8, true), (sp + 24, 8, true)]) := by
    change (p.pc, [(p.sp + 16, 8, true), (p.sp + 16 + 8, 8, true)]) = _
    rw [pc, stack, BitVec.add_assoc]
    rfl
  exact setupRetire 2 image run pc (pairGrant p _ _ w0 w1 (congrArg Prod.snd seen) align) effect seen

theorem thirdStep {base : Val} {s : State} {extent : Nat} {g : Geometry} (e : Entry base s extent g) :
    Step base (setup2 base s (afterSave s)) (setup3 base s)
      (site base 2, [(frame s + 16, 8, true), (frame s + 24, 8, true)]) := by
  have w2 : (afterSave s).canWrite (frame s + 16) 8 = true := by
    rw [afterSave, twoStores]; simpa only [frame_delta, BitVec.add_assoc] using e.stackWrite 8
  have w3 : (afterSave s).canWrite (frame s + 24) 8 = true := by
    rw [afterSave, twoStores]; simpa only [frame_delta, BitVec.add_assoc] using e.stackWrite 9
  have frameAlign : (frame s).toNat % 16 = 0 := by
    have := e.frameExtent
    rw [frameNat s (by omega)]
    have := e.alignedStack
    omega
  have a2 : (setup2 base s (afterSave s)).spAligned = true := (sp_alignment _).mpr frameAlign
  refine spillStep (base := base) (p := setup2 base s (afterSave s)) (q := setup3 base s)
    (sp := frame s) ?_ ?_ ?_ ?_ a2 ?_ ?_ (saveArguments base s a2 w2 w3)
  all_goals simp only [setup2, withFP, setup1]
  · exact appImageAgree e.image (saveAgree s (appFrameApart e.appFrame))
  · exact e.running
  · exact w2
  · exact w3

private theorem quietStep3 {base : Val} {p q : State} (image : HasImage base p.mem)
    (pc : p.pc = site base 3) (run : p.status = .Running)
    (effect : (program base).evalInst instructions[3]! p = q) :
    Step base p q (site base 3, []) := by
  have seen : observed p instructions[3]! = (site base 3, []) := by
    change (p.pc, []) = _
    rw [pc]
  refine setupRetire 3 image run pc (quiet p instructions[3]! (congrArg Prod.snd seen) rfl) effect seen

theorem step3 {base : Val} {s : State} {extent : Nat} {g : Geometry} (e : Entry base s extent g) :
    Step base (setup3 base s) (setup4 base s) (site base 3, []) :=
  quietStep3 (base := base) (p := setup3 base s) (q := setup4 base s) (appImageAgree e.image (prefixAgree s (appFrameApart e.appFrame))) rfl e.running (passOutput base s)

theorem step4 {base : Val} {s : State} {extent : Nat} {g : Geometry} (e : Entry base s extent g) :
    Step base (setup4 base s) (invoke base s) (site base 4, []) := by
  have loadedFull := appImageAgree e.image (prefixAgree s (appFrameApart e.appFrame))
  have at4 : (setup4 base s).pc = site base 4 := by simp only [setup4]
  have run4 : (setup4 base s).status = .Running := by
    simp only [setup4]
    exact e.running
  have obs4 : observed (setup4 base s) instructions[4]! = (site base 4, []) := by
    change ((setup4 base s).pc, []) = _
    rw [at4]
  have grant4 : granted (setup4 base s) instructions[4]! :=
    quiet (setup4 base s) instructions[4]! (congrArg Prod.snd obs4) rfl
  exact setupRetire (s := setup4 base s) (t := invoke base s) (base := base) 4 loadedFull run4 at4 grant4 (enterStream base s) obs4

theorem prefixSteps {base : Val} {s : State} {extent : Nat} {g : Geometry} (e : Entry base s extent g) :
    Retires base (prefixTrace base s) s (invoke base s) :=
  fiveRetires (firstStep e) (secondStep e) (thirdStep e) (step3 e) (step4 e)

end Libp2p.AppStream.ARM64
