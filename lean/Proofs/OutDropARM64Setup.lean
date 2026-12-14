import Proofs.OutDropARM64Call
import Proofs.ShellSizeARM64Steps

namespace Libp2p.OutDrop.ARM64

open Arm64
open MplexHeader.ARM64 (sp_alignment)
open QEvent.ARM64 (x1 x2)
open VarintLength.ARM64 (compareFlags)

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

def setupState (base : Addr) (s : State) (i : Nat) : State :=
  if i = 0 then s else
  let t := s.writeReg64 .sp (frame s)
  let t := if 2 ≤ i then t.writeReg64 .x29 (frame s) else t
  let t := if 3 ≤ i then t.writeReg64 x9 (s.mem.read64 (input s)) else t
  let t := if 4 ≤ i then
      t.writeReg64 x10 (if 9 ≤ i then update s else s.mem.read64 (state s)) else t
  let t := if 11 ≤ i then t.writeReg64 x11 (if 13 ≤ i then 768 else 1) else t
  let t := if 16 ≤ i then t.writeReg64 x2 (state s + 8) else t
  let t := if 17 ≤ i then t.writeReg64 x1 (slot s 8) else t
  let t := if 18 ≤ i then t.writeReg64 .x0 (slot s 2) else t
  let t := if 19 ≤ i then t.writeReg64 .lr (resume base) else t
  let m := savedFrame s (savedJob.take (if i ≤ 9 then 2 else if i ≤ 11 then 4
    else if i ≤ 13 then 6 else if i ≤ 14 then 8 else 10))
  let flags := if 7 ≤ i then compareFlags (s.mem.read64 (input s)) (s.mem.read64 (state s))
    else if 5 ≤ i then compareFlags (s.mem.read64 (state s)) 768 else s.pstate
  { t with mem := m, pstate := flags, pc := if 19 ≤ i then callee base else site base i }

theorem wrapperStep {base : Addr} {s t : State} {event : Event} (i : Fin 26)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val) (grants : granted s instructions[i.val]!)
    (effect : (program base).evalInst instructions[i.val]! s = t)
    (observation : observe s instructions[i.val]! = event) : Step base s t event := by
  subst t event
  apply Step.wrapper i pc running _ grants
  rw [pc]
  exact fetch loaded i

theorem stackOpening {base : Addr} {s : State} (e : Entry base s) :
    Step base s (setupState base s 1) (wrapperEvent base s 0) := by
  have pc : s.pc = site base 0 := by simpa [site] using e.pc
  have aligned := (sp_alignment s).mpr e.stackAlign
  have wa : s.mem.canWrite (frame s) 8 = true := by simpa [slot] using e.stackWrite 0
  have wb : s.mem.canWrite (frame s + 8#64) 8 = true := e.stackWrite 1
  have addr : frame s = s.sp + 18446744073709551520#64 := BitVec.sub_eq_add_neg _ _
  have obs : observe s instructions[0]! = wrapperEvent base s 0 := by
    simp [observe, instructions, evalAddrMode, wrapperEvent, slot, addr, pc, State.readReg64]
  apply wrapperStep 0 e.image e.running pc
  · refine ⟨?_, fun _ => aligned⟩
    intro access member
    change access ∈ (observe s instructions[0]!).2 at member
    rw [obs] at member
    simp only [wrapperEvent, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · simpa [slot] using wa
    · exact wb
  · have effect : (program base).evalInst instructions[0]! s =
        ((s.setMem ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64
          (frame s + 8) (s.readReg64 .lr))).writeReg64 .sp (frame s)).advancePC := by
      rw [addr] at wa wb ⊢
      simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
        State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, wa, wb, Memory.writeSized]
    change (program base).evalInst instructions[0]! s = _
    rw [effect]
    simp [setupState, savedFrame, savedJob, savedWord, slot, site, e.pc, State.advancePC,
      State.setMem, State.setPC, State.writeReg64]
  · exact obs

theorem pureWrapper {base : Addr} {s t : State} {event : Event} (i : Fin 26)
    (loaded : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = site base i.val) (noAccess : (observe s instructions[i.val]!).2 = [])
    (nonStack : stackGrant s instructions[i.val]!)
    (effect : (program base).evalInst instructions[i.val]! s = t)
    (seen : observe s instructions[i.val]! = event) : Step base s t event := by
  refine wrapperStep i loaded running pc ⟨?_, nonStack⟩ effect seen
  intro access member
  rw [noAccess] at member
  exact False.elim (List.not_mem_nil member)

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write

theorem setFramePointer {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 1) (setupState base s 2) (wrapperEvent base s 1) := by
  let t := setupState base s 1
  have hm : t.mem = savedFrame s [0, 1] := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 1 (hm ▸ wrapperImage e [0, 1]) live rfl
  · rfl
  · trivial
  · change (program base).evalInst instructions[1]! t = _
    simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm,
      State.readReg, State.writeReg, evalAddSub, AddWithCarry64, t, setupState,
      site, BitVec.add_assoc]
    all_goals first | rfl | (rw [BitVec.setWidth_add _ _ (by decide)]; simp [BitVec.add_comm])
  · rfl

theorem loadCount {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 2) (setupState base s 3) (wrapperEvent base s 2) := by
  let t := setupState base s 2
  have hm : t.mem = savedFrame s [0, 1] := rfl
  have live : t.status = .Running := e.running
  have word : t.mem.read64 (input s) = s.mem.read64 (input s) :=
    hm ▸ (savedAgree s [0, 1] e.inputFrame).read64
  have read : t.mem.canRead (input s) 8 = true := hm ▸ savedRead s [0, 1] _ _ e.countRead
  have seen : observe t instructions[2]! = wrapperEvent base s 2 := by
    simp [observe, instructions, evalAddrMode, wrapperEvent, t, setupState]
  apply wrapperStep 2 (hm ▸ wrapperImage e [0, 1]) live rfl
  · change granted t instructions[2]!
    refine ⟨?_, by simp [stackGrant, instructions, AddrMode.baseReg]⟩
    intro access member
    rw [seen] at member
    simp only [wrapperEvent, List.mem_singleton] at member
    subst access
    exact read
  · change (program base).evalInst instructions[2]! t = _
    have argument : t.regs.regs 0#5 = input s := rfl
    change t.mem.canRead (s.regs.regs 0#5) 8 = true at read
    change t.mem.read64 (s.regs.regs 0#5) = s.mem.read64 (s.regs.regs 0#5) at word
    have effect : (program base).evalInst instructions[2]! t =
        (t.writeReg64 x9 (s.mem.read64 (input s))).advancePC := by
      simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, read, Memory.readSized,
        State.writeReg, x9, argument, word]
    rw [effect]
    simp [t, setupState, site, BitVec.add_assoc]
  · exact seen

theorem loadLength {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 3) (setupState base s 4) (wrapperEvent base s 3) := by
  let t := setupState base s 3
  have hm : t.mem = savedFrame s [0, 1] := rfl
  have live : t.status = .Running := e.running
  have word : t.mem.read64 (state s) = s.mem.read64 (state s) := by
    rw [hm]
    have apart : MplexHeader.Disjoint (state s) 8 (frame s) 96 := by
      intro a h f
      obtain ⟨k, bound, address⟩ := h
      exact e.stateFrame a ⟨k, Nat.lt_of_lt_of_le bound (Nat.le_add_right _ _), address⟩ f
    exact (savedAgree s [0, 1] apart).read64
  have read : t.mem.canRead (state s) 8 = true := hm ▸ savedRead s [0, 1] _ _ e.lengthRead
  have seen : observe t instructions[3]! = wrapperEvent base s 3 := by
    simp [observe, instructions, evalAddrMode, wrapperEvent, t, setupState, x1]
  apply wrapperStep 3 (hm ▸ wrapperImage e [0, 1]) live rfl
  · change granted t instructions[3]!
    refine ⟨?_, by simp [stackGrant, instructions, AddrMode.baseReg, x1]⟩
    intro access member
    rw [seen] at member
    simp only [wrapperEvent, List.mem_singleton] at member
    subst access
    exact read
  · change (program base).evalInst instructions[3]! t = _
    have argument : t.regs.regs 1#5 = state s := rfl
    change t.mem.canRead (s.regs.regs 1#5) 8 = true at read
    change t.mem.read64 (s.regs.regs 1#5) = s.mem.read64 (s.regs.regs 1#5) at word
    have effect : (program base).evalInst instructions[3]! t =
        (t.writeReg64 x10 (s.mem.read64 (state s))).advancePC := by
      simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, evalAddrMode, read, Memory.readSized,
        State.writeReg, x1, x10, argument, word]
    rw [effect]
    simp [t, setupState, site, BitVec.add_assoc]
  · exact seen

theorem compareLength {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 4) (setupState base s 5) (wrapperEvent base s 4) := by
  let t := setupState base s 4
  have hm : t.mem = savedFrame s [0, 1] := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 4 (hm ▸ wrapperImage e [0, 1]) live rfl
  · rfl
  · trivial
  · change (t.setPState (compareFlags (s.mem.read64 (state s)) 768)).advancePC = _
    simp [t, setupState, site, State.setPState, BitVec.add_assoc]
  · rfl

theorem branchLength {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 5)
      (if capacity < length s then (setupState base s 5).setPC (site base 23)
        else setupState base s 6) (wrapperEvent base s 5) := by
  let t := setupState base s 5
  have hm : t.mem = savedFrame s [0, 1] := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 5 (hm ▸ wrapperImage e [0, 1]) live rfl
  · rfl
  · trivial
  · change (ShellSize.ARM64.program base).evalInst (.bCond .HI 72) t = _
    rw [ShellSize.ARM64.branch_hi base t (s.mem.read64 (state s)) 768 72 rfl]
    change (if capacity < length s then t.setPC (t.pc + 72) else t.advancePC) = _
    split <;> (simp [t, setupState, site, BitVec.add_assoc])
  · rfl

theorem compareCount {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 6) (setupState base s 7) (wrapperEvent base s 6) := by
  let t := setupState base s 6
  have hm : t.mem = savedFrame s [0, 1] := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 6 (hm ▸ wrapperImage e [0, 1]) live rfl
  · rfl
  · trivial
  · change (ShellSize.ARM64.program base).evalInst (.addSubShift .W64 .SUBS .xzr x9 x10 .LSL 0) t = _
    rw [ShellSize.ARM64.cmp]
    simp [t, setupState, site, State.setPState, x9, x10, BitVec.add_assoc]
  · rfl

theorem branchCount {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 7)
      (if length s < count s then (setupState base s 7).setPC (site base 23)
        else setupState base s 8) (wrapperEvent base s 7) := by
  let t := setupState base s 7
  have hm : t.mem = savedFrame s [0, 1] := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 7 (hm ▸ wrapperImage e [0, 1]) live rfl
  · rfl
  · trivial
  · change (ShellSize.ARM64.program base).evalInst (.bCond .HI 64) t = _
    rw [ShellSize.ARM64.branch_hi base t (s.mem.read64 (input s)) (s.mem.read64 (state s)) 64 rfl]
    change (if length s < count s then t.setPC (t.pc + 64) else t.advancePC) = _
    split <;> (simp [t, setupState, site, BitVec.add_assoc])
  · rfl

theorem subtractCount {base : Addr} {s : State} (e : Entry base s)
    (valid : accepts (length s) (count s)) :
    Step base (setupState base s 8) (setupState base s 9) (wrapperEvent base s 8) := by
  let t := setupState base s 8
  have hm : t.mem = savedFrame s [0, 1] := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 8 (hm ▸ wrapperImage e [0, 1]) live rfl
  · rfl
  · trivial
  · change (program base).evalInst (.addSubShift .W64 .SUB x10 x10 x9 .LSL 0) t = _
    have effect : (program base).evalInst (.addSubShift .W64 .SUB x10 x10 x9 .LSL 0) t =
        (t.writeReg64 x10 (t.readReg64 x10 - t.readReg64 x9)).advancePC := by
      simp [Program.evalInst, execInstWithSvc, execAddSubShift, shiftVal, shift64,
        evalAddSub, State.readReg, State.writeReg, Copy.ARM64.subtract]
    rw [effect]
    have value : s.mem.read64 (state s) - s.mem.read64 (input s) = update s := by
      apply BitVec.eq_of_toNat_eq
      have order : s.mem.read64 (input s) ≤ s.mem.read64 (state s) := valid.1
      rw [BitVec.toNat_sub_of_le order]
      unfold update length count
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (s.mem.read64 (state s)).isLt)]
    have regs : t.readReg64 x10 - t.readReg64 x9 = update s := value
    rw [regs]
    simp [t, setupState, site, x9, x10, BitVec.add_assoc]
    funext i
    split <;> simp_all
  · rfl

theorem stackPairEffect (base : Addr) (s : State) (offset : Addr) (a b : Reg)
    (aligned : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + offset) 8 = true)
    (w1 : s.mem.canWrite (s.sp + offset + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp offset)) s =
      (s.setMem ((s.mem.write64 (s.sp + offset) (s.readReg64 a)).write64
        (s.sp + offset + 8) (s.readReg64 b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, aligned, w0, w1, Memory.writeSized]

theorem spill9 {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 9) (setupState base s 10) (wrapperEvent base s 9) := by
  let t := setupState base s 9
  let slots : List (Fin 11) := [0, 1]
  have hm : t.mem = savedFrame s slots := rfl
  have live : t.status = .Running := e.running
  have align : t.spAligned = true := (sp_alignment t).mpr (stackAligned e)
  have wa : t.mem.canWrite (slot s 9) 8 = true :=
    hm ▸ (savedWrite s slots _ _).trans (e.stackWrite 9)
  have wb : t.mem.canWrite (slot s 10) 8 = true :=
    hm ▸ (savedWrite s slots _ _).trans (e.stackWrite 10)
  have obs : observe t instructions[9]! = wrapperEvent base s 9 := by
    simp [observe, instructions, wrapperEvent, evalAddrMode, slot, t, setupState,
      BitVec.add_assoc]
  apply wrapperStep 9 (hm ▸ wrapperImage e slots) live rfl
  · change granted t instructions[9]!
    refine ⟨?_, fun _ => align⟩
    intro access member
    rw [obs] at member
    simp only [wrapperEvent, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact wa
    · exact wb
  · change (program base).evalInst (.stp .W64 x1 x10 (.Offset .sp 72)) t = _
    have wb' : t.mem.canWrite (t.sp + 72#64 + 8#64) 8 = true := by
      change t.mem.canWrite (frame s + 72#64 + 8#64) 8 = true
      simpa only [slot, BitVec.add_assoc] using wb
    rw [stackPairEffect base t 72 x1 x10 align wa wb']
    simp [t, setupState, site, savedFrame, savedJob, savedWord, slot, x1, x9, x10, x11,
      BitVec.add_assoc]
    rfl
  · exact obs

theorem spill11 {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 11) (setupState base s 12) (wrapperEvent base s 11) := by
  let t := setupState base s 11
  let slots : List (Fin 11) := [0, 1, 9, 10]
  have hm : t.mem = savedFrame s slots := rfl
  have live : t.status = .Running := e.running
  have align : t.spAligned = true := (sp_alignment t).mpr (stackAligned e)
  have wa : t.mem.canWrite (slot s 2) 8 = true :=
    hm ▸ (savedWrite s slots _ _).trans (e.stackWrite 2)
  have wb : t.mem.canWrite (slot s 3) 8 = true :=
    hm ▸ (savedWrite s slots _ _).trans (e.stackWrite 3)
  have obs : observe t instructions[11]! = wrapperEvent base s 11 := by
    simp [observe, instructions, wrapperEvent, evalAddrMode, slot, t, setupState,
      BitVec.add_assoc]
  apply wrapperStep 11 (hm ▸ wrapperImage e slots) live rfl
  · change granted t instructions[11]!
    refine ⟨?_, fun _ => align⟩
    intro access member
    rw [obs] at member
    simp only [wrapperEvent, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact wa
    · exact wb
  · change (program base).evalInst (.stp .W64 x11 .xzr (.Offset .sp 16)) t = _
    have wb' : t.mem.canWrite (t.sp + 16#64 + 8#64) 8 = true := by
      change t.mem.canWrite (frame s + 16#64 + 8#64) 8 = true
      simpa only [slot, BitVec.add_assoc] using wb
    rw [stackPairEffect base t 16 x11 .xzr align wa wb']
    simp [t, setupState, site, savedFrame, savedJob, savedWord, slot, x1, x9, x10, x11,
      BitVec.add_assoc]
    rfl
  · exact obs

theorem spill13 {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 13) (setupState base s 14) (wrapperEvent base s 13) := by
  let t := setupState base s 13
  let slots : List (Fin 11) := [0, 1, 9, 10, 2, 3]
  have hm : t.mem = savedFrame s slots := rfl
  have live : t.status = .Running := e.running
  have align : t.spAligned = true := (sp_alignment t).mpr (stackAligned e)
  have wa : t.mem.canWrite (slot s 4) 8 = true :=
    hm ▸ (savedWrite s slots _ _).trans (e.stackWrite 4)
  have wb : t.mem.canWrite (slot s 5) 8 = true :=
    hm ▸ (savedWrite s slots _ _).trans (e.stackWrite 5)
  have obs : observe t instructions[13]! = wrapperEvent base s 13 := by
    simp [observe, instructions, wrapperEvent, evalAddrMode, slot, t, setupState,
      BitVec.add_assoc]
  apply wrapperStep 13 (hm ▸ wrapperImage e slots) live rfl
  · change granted t instructions[13]!
    refine ⟨?_, fun _ => align⟩
    intro access member
    rw [obs] at member
    simp only [wrapperEvent, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact wa
    · exact wb
  · change (program base).evalInst (.stp .W64 x11 x9 (.Offset .sp 32)) t = _
    have wb' : t.mem.canWrite (t.sp + 32#64 + 8#64) 8 = true := by
      change t.mem.canWrite (frame s + 32#64 + 8#64) 8 = true
      simpa only [slot, BitVec.add_assoc] using wb
    rw [stackPairEffect base t 32 x11 x9 align wa wb']
    simp [t, setupState, site, savedFrame, savedJob, savedWord, slot, x1, x9, x10, x11,
      BitVec.add_assoc]
    rfl
  · exact obs

theorem spill14 {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 14) (setupState base s 15) (wrapperEvent base s 14) := by
  let t := setupState base s 14
  let slots : List (Fin 11) := [0, 1, 9, 10, 2, 3, 4, 5]
  have hm : t.mem = savedFrame s slots := rfl
  have live : t.status = .Running := e.running
  have align : t.spAligned = true := (sp_alignment t).mpr (stackAligned e)
  have wa : t.mem.canWrite (slot s 6) 8 = true :=
    hm ▸ (savedWrite s slots _ _).trans (e.stackWrite 6)
  have wb : t.mem.canWrite (slot s 7) 8 = true :=
    hm ▸ (savedWrite s slots _ _).trans (e.stackWrite 7)
  have obs : observe t instructions[14]! = wrapperEvent base s 14 := by
    simp [observe, instructions, wrapperEvent, evalAddrMode, slot, t, setupState,
      BitVec.add_assoc]
  apply wrapperStep 14 (hm ▸ wrapperImage e slots) live rfl
  · change granted t instructions[14]!
    refine ⟨?_, fun _ => align⟩
    intro access member
    rw [obs] at member
    simp only [wrapperEvent, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact wa
    · exact wb
  · change (program base).evalInst (.stp .W64 .xzr x10 (.Offset .sp 48)) t = _
    have wb' : t.mem.canWrite (t.sp + 48#64 + 8#64) 8 = true := by
      change t.mem.canWrite (frame s + 48#64 + 8#64) 8 = true
      simpa only [slot, BitVec.add_assoc] using wb
    rw [stackPairEffect base t 48 .xzr x10 align wa wb']
    simp [t, setupState, site, savedFrame, savedJob, savedWord, slot, x1, x9, x10, x11,
      BitVec.add_assoc]
    rfl
  · exact obs

theorem setMode10 {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 10) (setupState base s 11) (wrapperEvent base s 10) := by
  let t := setupState base s 10
  have hm : t.mem = savedFrame s [0, 1, 9, 10] := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 10 (hm ▸ wrapperImage e [0, 1, 9, 10]) live rfl
  · rfl
  · trivial
  · change (t.writeReg64 x11 1).advancePC = _
    simp [t, setupState, site, x11, BitVec.add_assoc]
    all_goals funext i; split <;> simp_all
  · rfl

theorem setMode12 {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 12) (setupState base s 13) (wrapperEvent base s 12) := by
  let t := setupState base s 12
  have hm : t.mem = savedFrame s [0, 1, 9, 10, 2, 3] := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 12 (hm ▸ wrapperImage e [0, 1, 9, 10, 2, 3]) live rfl
  · rfl
  · trivial
  · change (t.writeReg64 x11 768).advancePC = _
    simp [t, setupState, site, x11, BitVec.add_assoc]
    all_goals funext i; split <;> simp_all
  · rfl

theorem payloadAddress {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 15) (setupState base s 16) (wrapperEvent base s 15) := by
  let t := setupState base s 15
  have hm : t.mem = savedFrame s savedJob := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 15 (hm ▸ wrapperImage e savedJob) live rfl
  · rfl
  · trivial
  · change (ShellSize.ARM64.program base).evalInst (.addSubImm .W64 .ADD x2 x1 8 false) t = _
    rw [ShellSize.ARM64.add_imm]
    simp [t, setupState, x1, x2, slot, site, BitVec.add_assoc]
  · rfl

theorem sourceAddress {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 16) (setupState base s 17) (wrapperEvent base s 16) := by
  let t := setupState base s 16
  have hm : t.mem = savedFrame s savedJob := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 16 (hm ▸ wrapperImage e savedJob) live rfl
  · rfl
  · trivial
  · change (ShellSize.ARM64.program base).evalInst (.addSubImm .W64 .ADD x1 .sp 64 false) t = _
    rw [ShellSize.ARM64.add_imm]
    simp [t, setupState, x1, x2, slot, site, BitVec.add_assoc]
  · rfl

theorem descriptorAddress {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 17) (setupState base s 18) (wrapperEvent base s 17) := by
  let t := setupState base s 17
  have hm : t.mem = savedFrame s savedJob := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 17 (hm ▸ wrapperImage e savedJob) live rfl
  · rfl
  · trivial
  · change (ShellSize.ARM64.program base).evalInst (.addSubImm .W64 .ADD .x0 .sp 16 false) t = _
    rw [ShellSize.ARM64.add_imm]
    simp [t, setupState, x1, x2, slot, site, BitVec.add_assoc]
  · rfl

theorem callCopy {base : Addr} {s : State} (e : Entry base s) :
    Step base (setupState base s 18) (setupState base s 19) (wrapperEvent base s 18) := by
  let t := setupState base s 18
  have hm : t.mem = savedFrame s savedJob := rfl
  have live : t.status = .Running := e.running
  apply pureWrapper 18 (hm ▸ wrapperImage e savedJob) live rfl
  · rfl
  · trivial
  · change (t.writeReg64 .lr (t.pc + 4)).setPC (t.pc + (-46584#64)) = _
    have pc : t.pc = site base 18 := rfl
    rw [pc, call_target]
    simp [t, setupState, site, resume, BitVec.add_assoc]
  · rfl

theorem setup_callee (base : Addr) (s : State) : setupState base s 19 = calleeState base s := by
  simp [setupState, calleeState, instructions, Program.evalInst, execInstWithSvc,
    execAddSubShift, shiftVal, shift64, evalAddSub, State.readReg, State.writeReg,
    compareFlags, State.setPState, x1, x2, x9, x10, x11, savedJob]
  funext i
  by_cases h30 : i = 30#5 <;> by_cases h11 : i = 11#5 <;> by_cases h10 : i = 10#5 <;>
    by_cases h9 : i = 9#5 <;> by_cases h2 : i = 2#5 <;> by_cases h1 : i = 1#5 <;>
    by_cases h0 : i = 0#5 <;> simp_all (config := { decide := true })

theorem prefixRun {base : Addr} {s : State} (e : Entry base s)
    (valid : accepts (length s) (count s)) :
    Retires base ((List.range 19).map (wrapperEvent base s)) s (calleeState base s) := by
  have len := branchLength e
  rw [if_neg (Nat.not_lt_of_ge valid.2)] at len
  have cnt := branchCount e
  rw [if_neg (Nat.not_lt_of_ge valid.1)] at cnt
  rw [← setup_callee]
  exact .next (stackOpening e)
    (.next (setFramePointer e)
    (.next (loadCount e)
    (.next (loadLength e)
    (.next (compareLength e)
    (.next len
    (.next (compareCount e)
    (.next cnt
    (.next (subtractCount e valid)
    (.next (spill9 e)
    (.next (setMode10 e)
    (.next (spill11 e)
    (.next (setMode12 e)
    (.next (spill13 e)
    (.next (spill14 e)
    (.next (payloadAddress e)
    (.next (sourceAddress e)
    (.next (descriptorAddress e)
    (.next (callCopy e) (.done _)))))))))))))))))))

end Libp2p.OutDrop.ARM64
