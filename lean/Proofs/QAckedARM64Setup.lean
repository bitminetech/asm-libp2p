import Proofs.QAckedARM64Call

namespace Libp2p.QAcked.ARM64

open Arm64
open MplexHeader (Disjoint subspan)
open MplexHeader.ARM64 (sp_alignment)

variable [placement : Placement]

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

/-- Expected register and save-slot contents before each instruction that sets up the real call. -/
def setup (base : Val) (s : State) (i : Nat) : State :=
  if i = 0 then s else
    let regs := s.regs
    let regs := if 2 ≤ i then regs.write 29#5 (frame s) else regs
    let regs := if 8 ≤ i then regs.write 19#5 (ack s) else regs
    let regs := if 9 ≤ i then regs.write 20#5 (node s) else regs
    let regs := if 10 ≤ i then regs.write 0#5 (s.mem.read64 (ack s)) else regs
    let regs := if 12 ≤ i then regs.write 0#5 (node s) else regs
    let regs := if 13 ≤ i then regs.write 1#5 (slot s 12) else regs
    let regs := if 14 ≤ i then regs.write 2#5 (slot s 13) else regs
    let regs := if 15 ≤ i then regs.write 30#5 (site base 15) else regs
    { s with
      regs := regs
      sp := frame s
      mem := spent s (if 11 ≤ i then 13 else if 7 ≤ i then 12 else if 6 ≤ i then 10
        else if 5 ≤ i then 8 else if 4 ≤ i then 6 else if 3 ≤ i then 4 else 2)
      pc := if 15 ≤ i then leaf base else site base i }

def ready (base : Val) (s : State) : State := setup base s 15

theorem ready_args (base : Val) (s : State) : Prepared base s (ready base s) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem setup_align {base : Val} {s : State} {q : QStreamOf.Lookup}
    (entry : Entry base s q) {i : Nat} (pos : i ≠ 0) :
    (setup base s i).spAligned = true := by
  apply (sp_alignment _).mpr
  have h := entry.stackAligned
  have frameFits := entry.hasFrame
  simp only [setup, pos, if_false, frame_nat s frameFits]
  omega

omit placement in
theorem pc_next (base : Val) (i : Nat) : site base i + 4#64 = site base (i + 1) := by
  simp only [site, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

theorem branch_effect (base : Val) (s : State) (pc : s.pc = site base 14) :
    (program base).evalInst instructions[14]! s =
      (s.writeReg64 .lr (site base 15)).setPC (leaf base) := by
  change (s.writeReg64 .lr (s.pc + 4)).setPC (s.pc + callDelta) = _
  rw [pc, call_target]
  change (s.writeReg64 .lr (site base 14 + 4#64)).setPC _ = _
  rw [pc_next]

private theorem observe {base : Val} {s t : State} {event : Access} (i : Fin 32)
    (running : s.status = .Running) (pc : s.pc = site base i) (image : HasImage base s.mem)
    (grant : granted s instructions[i.val]!)
    (step : (program base).evalInst instructions[i.val]! s = t)
    (trace : observed s instructions[i.val]! = event) : Step base s t event := by
  subst t event
  exact caller_step i running pc image grant

private theorem stage {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) (i k : Nat) (bound : i < 32)
    (running : (setup base s i).status = s.status)
    (memory : (setup base s i).mem = spent s k)
    (pc : (setup base s i).pc = site base i) (event : Access)
    (permit : granted (setup base s i) instructions[i]!)
    (effect : (program base).evalInst instructions[i]! (setup base s i) = setup base s (i + 1))
    (observation : observed (setup base s i) instructions[i]! = event) :
    Step base (setup base s i) (setup base s (i + 1)) event :=
  observe ⟨i, bound⟩ (running.trans e.running) pc (memory.symm ▸ spent_loaded e k) permit effect observation

private theorem pair_effect (base : Val) (s : State) (off : Val) (a b : Reg)
    (align : s.spAligned = true)
    (w0 : s.mem.canWrite (s.sp + off) 8 = true)
    (w1 : s.mem.canWrite (s.sp + off + 8#64) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp off)) s =
      (s.setMem ((s.mem.write64 (s.sp + off) (s.readReg64 a)).write64
        (s.sp + off + 8) (s.readReg64 b))).advancePC := by
  simp [Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, align, w0, w1, Memory.writeSized]

private theorem frame_effect (base : Val) (s : State) (align : s.spAligned = true)
    (w0 : s.mem.canWrite (frame s) 8 = true) (w1 : s.mem.canWrite (frame s + 8#64) 8 = true) :
    (program base).evalInst instructions[0]! s =
      ((s.setMem ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64
        (frame s + 8) (s.readReg64 .lr))).writeReg64 .sp (frame s)).advancePC := by
  have bits : frame s = s.sp + 18446744073709551504#64 := by
    unfold frame
    rw [BitVec.sub_eq_add_neg]
    rfl
  rw [bits] at w0 w1 ⊢
  simp [instructions, Program.evalInst, execInstWithSvc, checkAddrSPAligned, evalAddrMode,
    State.readReg64, checkRegSPAligned, AddrMode.baseReg, align, w0, w1, Memory.writeSized]

private theorem initial {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base s (setup base s 1) (site base 0, pair s 0 1 true) := by
  have align := (sp_alignment s).mpr e.stackAligned
  have w0 : s.mem.canWrite (frame s) 8 = true := by
    have h := e.stackWrite 0
    simpa [slot] using h
  have w1 : s.mem.canWrite (frame s + 8#64) 8 = true := e.stackWrite 1
  have pc : s.pc = site base 0 := by simp [site, e.entryPC]
  have obs : observed s instructions[0]! = (site base 0, pair s 0 1 true) := by
    simp [observed, instructions, evalAddrMode, frame, BitVec.sub_eq_add_neg, slot, pair, e.entryPC,
      site, State.readReg64]
  apply observe 0 e.running pc e.wrapper
  · refine ⟨?_, fun _ => align⟩
    intro a n w h
    change (a, n, w) ∈ (observed s instructions[0]!).2 at h
    rw [obs] at h
    simp [pair] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact e.stackWrite 0
    · exact e.stackWrite 1
  · change (program base).evalInst instructions[0]! s = _
    rw [frame_effect base s align w0 w1]
    change { s with mem := ((s.mem.write64 (frame s) (s.readReg64 .x29)).write64
      (frame s + 8#64) (s.readReg64 .lr)), sp := frame s, pc := s.pc + 4#64 } = _
    rw [pc, pc_next]
    have mem : (s.mem.write64 (frame s) (s.readReg64 .x29)).write64 (frame s + 8#64)
        (s.readReg64 .lr) = spent s 2 := by
      change (s.mem.write64 (frame s) _).write64 _ _ =
        (s.mem.write64 (frame s + 0#64) _).write64 _ _
      rw [BitVec.add_zero]
      rfl
    rw [mem]
    rfl
  · exact obs

attribute [local simp] State.readReg64 State.writeReg64 State.advancePC State.setMem State.setPC
attribute [local simp] RegFile.read RegFile.write
attribute [local irreducible] spent

private theorem stage2 {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) :
    Step base (setup base s 2) (setup base s 3) (site base 2, pair s 2 3 true) := by
  have aligned := setup_align e (i := 2) (by decide)
  have w0 : (spent s 2).canWrite (slot s 2) 8 = true :=
    (spent_canWrite s 2 _ _).trans (e.stackWrite 2)
  have w1 : (spent s 2).canWrite (slot s 3) 8 = true :=
    (spent_canWrite s 2 _ _).trans (e.stackWrite 3)
  have addr : frame s + 16#64 + 8#64 = frame s + 24#64 := by
    rw [BitVec.add_assoc]
    rfl
  have obs : observed (setup base s 2) instructions[2]! = (site base 2, pair s 2 3 true) := by
    simp [observed, instructions, evalAddrMode, setup, addr, pair, slot] <;> decide
  apply stage e 2 2 (by decide) rfl rfl rfl _
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w h
    rw [obs] at h
    simp [pair] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  · have effect := pair_effect base (setup base s 2) 16 (.gpr 19) (.gpr 20)
        aligned w0 (by change (spent s 2).canWrite (frame s + 16#64 + 8#64) 8 = true; rw [addr]; exact w1)
    refine effect.trans ?_
    have memory : ((spent s 2).write64 (slot s 2) (saved s 2)).write64
        (slot s 3) (saved s 3) = spent s 4 := by
      unfold spent
      rfl
    change { setup base s 2 with mem := ((spent s 2).write64 (slot s 2) (saved s 2)).write64 (frame s + 16#64 + 8#64) (saved s 3), pc := site base 2 + 4#64 } = _
    rw [addr, pc_next, show frame s + 24#64 = slot s 3 by rfl, memory]
    rfl
  · exact obs

private theorem stage3 {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) :
    Step base (setup base s 3) (setup base s 4) (site base 3, pair s 4 5 true) := by
  have aligned := setup_align e (i := 3) (by decide)
  have w0 : (spent s 4).canWrite (slot s 4) 8 = true :=
    (spent_canWrite s 4 _ _).trans (e.stackWrite 4)
  have w1 : (spent s 4).canWrite (slot s 5) 8 = true :=
    (spent_canWrite s 4 _ _).trans (e.stackWrite 5)
  have addr : frame s + 32#64 + 8#64 = frame s + 40#64 := by
    rw [BitVec.add_assoc]
    rfl
  have obs : observed (setup base s 3) instructions[3]! = (site base 3, pair s 4 5 true) := by
    simp [observed, instructions, evalAddrMode, setup, addr, pair, slot] <;> decide
  apply stage e 3 4 (by decide) rfl rfl rfl _
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w h
    rw [obs] at h
    simp [pair] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  · have effect := pair_effect base (setup base s 3) 32 (.gpr 21) (.gpr 22)
        aligned w0 (by change (spent s 4).canWrite (frame s + 32#64 + 8#64) 8 = true; rw [addr]; exact w1)
    refine effect.trans ?_
    have memory : ((spent s 4).write64 (slot s 4) (saved s 4)).write64
        (slot s 5) (saved s 5) = spent s 6 := by
      unfold spent
      rfl
    change { setup base s 3 with mem := ((spent s 4).write64 (slot s 4) (saved s 4)).write64 (frame s + 32#64 + 8#64) (saved s 5), pc := site base 3 + 4#64 } = _
    rw [addr, pc_next, show frame s + 40#64 = slot s 5 by rfl, memory]
    rfl
  · exact obs

private theorem stage4 {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) :
    Step base (setup base s 4) (setup base s 5) (site base 4, pair s 6 7 true) := by
  have aligned := setup_align e (i := 4) (by decide)
  have w0 : (spent s 6).canWrite (slot s 6) 8 = true :=
    (spent_canWrite s 6 _ _).trans (e.stackWrite 6)
  have w1 : (spent s 6).canWrite (slot s 7) 8 = true :=
    (spent_canWrite s 6 _ _).trans (e.stackWrite 7)
  have addr : frame s + 48#64 + 8#64 = frame s + 56#64 := by
    rw [BitVec.add_assoc]
    rfl
  have obs : observed (setup base s 4) instructions[4]! = (site base 4, pair s 6 7 true) := by
    simp [observed, instructions, evalAddrMode, setup, addr, pair, slot] <;> decide
  apply stage e 4 6 (by decide) rfl rfl rfl _
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w h
    rw [obs] at h
    simp [pair] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  · have effect := pair_effect base (setup base s 4) 48 (.gpr 23) (.gpr 24)
        aligned w0 (by change (spent s 6).canWrite (frame s + 48#64 + 8#64) 8 = true; rw [addr]; exact w1)
    refine effect.trans ?_
    have memory : ((spent s 6).write64 (slot s 6) (saved s 6)).write64
        (slot s 7) (saved s 7) = spent s 8 := by
      unfold spent
      rfl
    change { setup base s 4 with mem := ((spent s 6).write64 (slot s 6) (saved s 6)).write64 (frame s + 48#64 + 8#64) (saved s 7), pc := site base 4 + 4#64 } = _
    rw [addr, pc_next, show frame s + 56#64 = slot s 7 by rfl, memory]
    rfl
  · exact obs

private theorem stage5 {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) :
    Step base (setup base s 5) (setup base s 6) (site base 5, pair s 8 9 true) := by
  have aligned := setup_align e (i := 5) (by decide)
  have w0 : (spent s 8).canWrite (slot s 8) 8 = true :=
    (spent_canWrite s 8 _ _).trans (e.stackWrite 8)
  have w1 : (spent s 8).canWrite (slot s 9) 8 = true :=
    (spent_canWrite s 8 _ _).trans (e.stackWrite 9)
  have addr : frame s + 64#64 + 8#64 = frame s + 72#64 := by
    rw [BitVec.add_assoc]
    rfl
  have obs : observed (setup base s 5) instructions[5]! = (site base 5, pair s 8 9 true) := by
    simp [observed, instructions, evalAddrMode, setup, addr, pair, slot] <;> decide
  apply stage e 5 8 (by decide) rfl rfl rfl _
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w h
    rw [obs] at h
    simp [pair] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  · have effect := pair_effect base (setup base s 5) 64 (.gpr 25) (.gpr 26)
        aligned w0 (by change (spent s 8).canWrite (frame s + 64#64 + 8#64) 8 = true; rw [addr]; exact w1)
    refine effect.trans ?_
    have memory : ((spent s 8).write64 (slot s 8) (saved s 8)).write64
        (slot s 9) (saved s 9) = spent s 10 := by
      unfold spent
      rfl
    change { setup base s 5 with mem := ((spent s 8).write64 (slot s 8) (saved s 8)).write64 (frame s + 64#64 + 8#64) (saved s 9), pc := site base 5 + 4#64 } = _
    rw [addr, pc_next, show frame s + 72#64 = slot s 9 by rfl, memory]
    rfl
  · exact obs

private theorem stage6 {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) :
    Step base (setup base s 6) (setup base s 7) (site base 6, pair s 10 11 true) := by
  have aligned := setup_align e (i := 6) (by decide)
  have w0 : (spent s 10).canWrite (slot s 10) 8 = true :=
    (spent_canWrite s 10 _ _).trans (e.stackWrite 10)
  have w1 : (spent s 10).canWrite (slot s 11) 8 = true :=
    (spent_canWrite s 10 _ _).trans (e.stackWrite 11)
  have addr : frame s + 80#64 + 8#64 = frame s + 88#64 := by
    rw [BitVec.add_assoc]
    rfl
  have obs : observed (setup base s 6) instructions[6]! = (site base 6, pair s 10 11 true) := by
    simp [observed, instructions, evalAddrMode, setup, addr, pair, slot] <;> decide
  apply stage e 6 10 (by decide) rfl rfl rfl _
  · refine ⟨?_, fun _ => aligned⟩
    intro a n w h
    rw [obs] at h
    simp [pair] at h
    rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact w0
    · exact w1
  · have effect := pair_effect base (setup base s 6) 80 (.gpr 27) (.gpr 28)
        aligned w0 (by change (spent s 10).canWrite (frame s + 80#64 + 8#64) 8 = true; rw [addr]; exact w1)
    refine effect.trans ?_
    have memory : ((spent s 10).write64 (slot s 10) (saved s 10)).write64
        (slot s 11) (saved s 11) = spent s 12 := by
      unfold spent
      rfl
    change { setup base s 6 with mem := ((spent s 10).write64 (slot s 10) (saved s 10)).write64 (frame s + 80#64 + 8#64) (saved s 11), pc := site base 6 + 4#64 } = _
    rw [addr, pc_next, show frame s + 88#64 = slot s 11 by rfl, memory]
    rfl
  · exact obs


private theorem add_offset (base : Val) (s : State) (r : Reg) (imm : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD r .sp imm false) s =
      (s.writeReg64 r (s.sp + imm.zeroExtend 64)).advancePC := by
  simp [Program.evalInst, execInstWithSvc, execAddSubImm,
    State.readReg, State.writeReg, evalAddSub, AddWithCarry64]
  rw [BitVec.setWidth_add _ _ (by decide)]
  simp [BitVec.add_comm, State.readReg64, BitVec.zeroExtend]

private theorem move_reg (base : Val) (s : State) (r src : Reg) :
    (program base).evalInst (.logicalShift .W64 .ORR r .xzr src .LSL 0) s =
      (s.writeReg64 r (s.readReg64 src)).advancePC := by
  change (s.writeReg64 r (0#64 ||| (s.readReg64 src <<< (0 : Nat)))).advancePC = _
  rw [BitVec.shiftLeft_zero, BitVec.zero_or]

private theorem stage9 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 9) (setup base s 10) (site base 9, [(ack s, 8, false)]) := by
  have grant := spent_canRead s 12 _ _ e.ackRead
  have obs : observed (setup base s 9) instructions[9]! =
      (site base 9, [(ack s, 8, false)]) := by
    simp [observed, evalAddrMode, instructions, setup]
  apply stage e 9 12 (by decide) rfl rfl rfl _
  · refine ⟨?_, ?_⟩
    · intro a n w h
      rw [obs] at h
      simp at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact grant
    · simp [instructions, AddrMode.baseReg]
  · have same := (spent_agree s 12 (n := 8) (fun a a8 stack =>
      e.ackFrame a (subspan (offset := 0) (by decide : 0 + 8 ≤ ackBytes) a8) stack)).read64
    simp only [BitVec.add_zero] at same
    have grant' : (setup base s 9).mem.canRead ((setup base s 9).regs.regs (19#5)) 8 = true := grant
    simp [instructions, Program.evalInst, execInstWithSvc, execLdr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, grant', Memory.readSized, State.writeReg]
    change ((setup base s 9).writeReg64 .x0 ((spent s 12).read64 (ack s))).setPC
      (site base 9 + 4#64) = _
    rw [same, pc_next]
    rfl
  · exact obs

private theorem stage10 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 10) (setup base s 11) (site base 10, [(slot s 12, 8, true)]) := by
  have grant := (spent_canWrite s 12 _ _).trans (e.stackWrite 12)
  have align := setup_align e (i := 10) (by decide)
  have obs : observed (setup base s 10) instructions[10]! =
      (site base 10, [(slot s 12, 8, true)]) := rfl
  apply stage e 10 12 (by decide) rfl rfl rfl _
  · refine ⟨?_, fun _ => align⟩
    intro a n w h
    rw [obs] at h
    simp at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact grant
  · have grant' : (setup base s 10).mem.canWrite ((setup base s 10).sp + 96#64) 8 = true := grant
    simp [instructions, Program.evalInst, execInstWithSvc, execStr, checkAddrSPAligned,
      checkRegSPAligned, AddrMode.baseReg, evalAddrMode, align, grant', Memory.writeSized]
    change { setup base s 10 with mem := ((spent s 12).write64 (slot s 12) (saved s 12)), pc := site base 10 + 4#64 } = _
    have mem : (spent s 12).write64 (slot s 12) (saved s 12) = spent s 13 := by
      unfold spent
      rfl
    rw [mem, pc_next]
    rfl
  · exact obs

private theorem stage1 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 1) (setup base s 2) (site base 1, []) := by
  apply stage e 1 2 (by decide) rfl rfl rfl _
  · simp [granted, observed, instructions]
  · refine (add_offset base (setup base s 1) .x29 0).trans ?_
    change { ((setup base s 1).writeReg64 .x29 (frame s + 0#64)) with pc := site base 1 + 4#64 } = _
    rw [pc_next, BitVec.add_zero]
    rfl
  · rfl

private theorem stage7 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 7) (setup base s 8) (site base 7, []) := by
  apply stage e 7 12 (by decide) rfl rfl rfl _
  · simp [granted, observed, instructions]
  · refine (move_reg base (setup base s 7) (.gpr 19) .x0).trans ?_
    change { ((setup base s 7).writeReg64 _ _) with pc := site base 7 + 4#64 } = _
    rw [pc_next]
    rfl
  · rfl

private theorem stage8 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 8) (setup base s 9) (site base 8, []) := by
  apply stage e 8 12 (by decide) rfl rfl rfl _
  · simp [granted, observed, instructions]
  · refine (move_reg base (setup base s 8) (.gpr 20) (.gpr 1)).trans ?_
    change { ((setup base s 8).writeReg64 _ _) with pc := site base 8 + 4#64 } = _
    rw [pc_next]
    rfl
  · rfl

private theorem stage11 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 11) (setup base s 12) (site base 11, []) := by
  apply stage e 11 13 (by decide) rfl rfl rfl _
  · simp [granted, observed, instructions]
  · refine (move_reg base (setup base s 11) .x0 (.gpr 20)).trans ?_
    change { ((setup base s 11).writeReg64 _ _) with pc := site base 11 + 4#64 } = _
    rw [pc_next]
    rfl
  · rfl

private theorem stage12 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 12) (setup base s 13) (site base 12, []) := by
  apply stage e 12 13 (by decide) rfl rfl rfl _
  · simp [granted, observed, instructions]
  · refine (add_offset base (setup base s 12) (.gpr 1) 96).trans ?_
    change { ((setup base s 12).writeReg64 _ _) with pc := site base 12 + 4#64 } = _
    rw [pc_next]
    rfl
  · rfl

private theorem stage13 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 13) (setup base s 14) (site base 13, []) := by
  apply stage e 13 13 (by decide) rfl rfl rfl _
  · simp [granted, observed, instructions]
  · refine (add_offset base (setup base s 13) (.gpr 2) 104).trans ?_
    change { ((setup base s 13).writeReg64 _ _) with pc := site base 13 + 4#64 } = _
    rw [pc_next]
    rfl
  · rfl

private theorem stage14 {base : Val} {s : State} {q : QStreamOf.Lookup} (e : Entry base s q) :
    Step base (setup base s 14) (setup base s 15) (site base 14, []) := by
  apply stage e 14 13 (by decide) rfl rfl rfl _
  · simp [granted, observed, instructions]
  · refine (branch_effect base (setup base s 14) rfl).trans ?_
    rfl
  · rfl

theorem setup_steps {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) : Retires base (setupTrace base s) s (ready base s) :=
  .next (initial e) (.next (stage1 e) (.next (stage2 e) (.next (stage3 e) (.next (stage4 e) (.next (stage5 e) (.next (stage6 e) (.next (stage7 e) (.next (stage8 e) (.next (stage9 e) (.next (stage10 e) (.next (stage11 e) (.next (stage12 e) (.next (stage13 e) (.next (stage14 e) (.done _)))))))))))))))

theorem call_steps {base : Val} {s : State} {q : QStreamOf.Lookup}
    (e : Entry base s q) :
    ∃ t, Retires base (setupTrace base s ++ lookupTrace base s q) s t ∧
      QStreamOf.ARM64.Exit (ready base s) t (BitVec.ofNat 64 q.result) := by
  have prepared := ready_args base s
  obtain ⟨t, run, exits⟩ := lookup_execution q (lookup_entry e prepared)
  rw [lookup_trace q prepared] at run
  exact ⟨t, (setup_steps e).append run, exits⟩

end Libp2p.QAcked.ARM64
