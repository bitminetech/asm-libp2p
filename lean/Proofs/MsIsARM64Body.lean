import Proofs.MsIsARM64Prefix

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open ByteEquality.ARM64 (Event)

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

private abbrev x10 : Reg := .gpr 10
private abbrev x11 : Reg := .gpr 11
private abbrev x12 : Reg := .gpr 12

def bodyState (base : Address) (s : State) (i : Nat) : State :=
  let p := front base s 5
  let h := p.writeReg64 x10 (header s)
  let n := h.writeReg64 x11 (held s)
  let d := h.writeReg64 x11 (held s - header s)
  let m := d.writeReg64 x12 136
  let a := m.setMem (written s 5)
  let b := m.setMem (written s 7)
  let c := m.setMem (written s 9)
  let r := c.writeReg64 .x2 (rightBase s)
  let l := r.writeReg64 .x1 (leftBase s)
  let j := l.writeReg64 .x0 (stackWord s 4)
  let state := match i with
    | 6 => p | 7 => h | 8 => n | 9 => d | 10 => m | 11 => a | 12 => b
    | 13 => c | 14 => r | 15 => l | _ => j
  state.setPC (base + BitVec.ofNat 64 (4 * i))

private theorem bodyOp {base : Address} {s : State} {i : Site}
    (_pos : 6 ≤ i.val) (_endSite : i.val ≤ 16) :
    (bodyState base s i.val).status = s.status ∧
    (bodyState base s i.val).sp = frameEnd s ∧
    (bodyState base s i.val).pc = pcAt base i := by
  unfold bodyState
  split <;> exact ⟨rfl, rfl, rfl⟩

private theorem bodyMem {base : Address} {s : State} (i : Nat) :
    (bodyState base s i).mem = written s
      (if i ≤ 10 ∧ 6 ≤ i then 3 else if i = 11 then 5 else if i = 12 then 7 else 9) := by
  unfold bodyState
  split
  all_goals
    simp +arith only [State.setPC, State.setMem, State.writeReg64, front, framed,
      State.setPState, Nat.reduceLeDiff] <;> grind only

private theorem bodyAlignment {base : Address} {s : State} (e : Entry base s) {i : Site}
    (_pos : 6 ≤ i.val) (_endSite : i.val ≤ 16) :
    (bodyState base s i.val).spAligned = true := by
  apply (MplexHeader.ARM64.sp_alignment _).mpr
  rw [(bodyOp _pos _endSite).2.1]
  exact frameAligned e

private theorem bodyStep {base : Address} {s after : State} (e : Entry base s) (i : Site)
    (lo : 6 ≤ i.val) (hi : i.val ≤ 16)
    (permits : granted (bodyState base s i.val) instructions[i.val]!)
    (effect : (program base).evalInst instructions[i.val]! (bodyState base s i.val) = after)
    (trace : observed (bodyState base s i.val) instructions[i.val]! = wrapperObserve base s i) :
    LocalStep base (bodyState base s i.val) after (wrapperObserve base s i) := by
  have registers := bodyOp (base := base) (s := s) lo hi
  refine wrapperStep i ?_ (registers.1.trans e.live) registers.2.2 permits effect trace
  rw [bodyMem]
  exact writtenWrapper e _


private theorem siteObserved (base : Address) (s : State) (i : Site)
    (lo : 6 ≤ i.val) (hi : i.val ≤ 16) :
    observed (bodyState base s i.val) instructions[i.val]! = wrapperObserve base s i := by
  have cases : i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨
    i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have pc := (bodyOp (base := base) (s := s) lo hi).2.2
    simp only [wrapperObserve, observed, pc, h, instructions, List.getElem!_cons_succ,
      List.getElem!_cons_zero, evalAddrMode]
  all_goals
    first
    | rfl
    | simp [bodyState, front, framed, State.readReg64, State.writeReg64, State.setMem,
        State.setPC, State.setPState, RegFile.read, RegFile.write, record, stackAt, pcAt, h, BitVec.add_assoc]

private theorem siteGranted {base : Address} {s : State} (e : Entry base s) (i : Site)
    (lo : 6 ≤ i.val) (hi : i.val ≤ 16) :
    granted (bodyState base s i.val) instructions[i.val]! := by
  have agree := siteObserved base s i lo hi
  have align := bodyAlignment e lo hi
  constructor
  · intro a seen
    rw [agree] at seen
    have cases : i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨
      i.val = 11 ∨ i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 := by omega
    rcases cases with h | h | h | h | h | h | h | h | h | h | h
    all_goals
      simp only [wrapperObserve, h, List.mem_cons, List.not_mem_nil, or_false] at seen
    all_goals
      rcases seen with rfl | rfl
      all_goals
        rw [bodyMem]
        first
        | exact writtenReadable s _ _ _ e.headerReadable.1
        | exact writtenReadable s _ _ _ e.headerReadable.2
        | rw [writtenWritable]
          first
          | exact e.stackWritable 4
          | exact e.stackWritable 5
          | exact e.stackWritable 6
          | exact e.stackWritable 7
          | exact e.stackWritable 8
          | exact e.stackWritable 9
  · cases instructions[i.val]! <;> first
    | exact trivial
    | exact fun _ => align
    | rename_i width _ _ _ <;> cases width <;> first | exact trivial | exact fun _ => align
    | rename_i width _ _ _ _ <;> cases width <;> first | exact trivial | exact fun _ => align

private theorem stepAt {base : Address} {s t : State} (e : Entry base s)
    (i : Site) (lo : 6 ≤ i.val) (hi : i.val ≤ 16)
    (effect : (program base).evalInst instructions[i.val]! (bodyState base s i.val) = t) :
    LocalStep base (bodyState base s i.val) t (wrapperObserve base s i) :=
  bodyStep e i lo hi (siteGranted e i lo hi) effect (siteObserved base s i lo hi)

private theorem body6 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 6) (bodyState base s 7) (wrapperObserve base s 6) := by
  apply stepAt e 6 (by decide) (by decide)
  change (program base).evalInst (.ldr .W64 .X64 false (Reg.gpr 10) (.Offset .x0 16))
    (bodyState base s 6) = _
  have baseReg : (bodyState base s 6).readReg64 .x0 = record s := by
    simp [bodyState, front, framed, State.readReg64, State.writeReg64, State.setMem, State.setPC,
      State.setPState, RegFile.read, RegFile.write, record]
  have grant : (bodyState base s 6).mem.canRead ((bodyState base s 6).readReg64 .x0 + 16) 8 = true := by
    rw [baseReg, bodyMem]
    exact writtenReadable s 3 _ _ e.headerReadable.2
  rw [loadRecord _ _ _ _ grant, baseReg, bodyMem]
  change ((bodyState base s 6).writeReg64 (.gpr 10) ((written s 3).read64 (record s + 16))).advancePC = _
  rw [(headerUnchanged e 3).2]
  change (bodyState base s 7).setPC (base + 24#64 + 4#64) = _
  rw [BitVec.add_assoc]
  rfl

private theorem body7 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 7) (bodyState base s 8) (wrapperObserve base s 7) := by
  apply stepAt e 7 (by decide) (by decide)
  change (program base).evalInst (.ldr .W64 .X64 false (Reg.gpr 11) (.Offset .x0 8))
    (bodyState base s 7) = _
  have baseReg : (bodyState base s 7).readReg64 .x0 = record s := by
    simp [bodyState, front, framed, State.readReg64, State.writeReg64, State.setMem, State.setPC,
      State.setPState, RegFile.read, RegFile.write, record]
  have grant : (bodyState base s 7).mem.canRead ((bodyState base s 7).readReg64 .x0 + 8) 8 = true := by
    rw [baseReg, bodyMem]
    exact writtenReadable s 3 _ _ e.headerReadable.1
  rw [loadRecord _ _ _ _ grant, baseReg, bodyMem]
  change ((bodyState base s 7).writeReg64 (.gpr 11) ((written s 3).read64 (record s + 8))).advancePC = _
  rw [(headerUnchanged e 3).1]
  change (bodyState base s 8).setPC (base + 28#64 + 4#64) = _
  rw [BitVec.add_assoc]
  rfl

private theorem addWords (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.add_comm]

private theorem arithmetic8 (base : Address) (t : State) :
    (program base).evalInst instructions[8]! t =
      (t.writeReg64 x11 (t.readReg64 x11 - t.readReg64 x10)).advancePC := by
  change ((t.writeReg64 x11 (AddWithCarry64 (t.readReg64 x11)
    (~~~(t.readReg64 x10 <<< (0 : Nat))) true).1).advancePC) = _
  rw [BitVec.shiftLeft_zero, Copy.ARM64.subtract]

private theorem move13 (base : Address) (t : State) :
    (program base).evalInst instructions[13]! t =
      (t.writeReg64 .x2 (t.readReg64 .x1)).advancePC := by
  simp [instructions, Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal,
    State.readReg, State.readReg64, State.writeReg, shift64]

private theorem addImm (base : Address) (t : State) (dst src : Reg) (offset : BitVec 12) :
    (program base).evalInst (.addSubImm .W64 .ADD dst src offset false) t =
      (t.writeReg64 dst (t.readReg64 src + offset.zeroExtend 64)).advancePC := by
  change (t.writeReg64 dst (AddWithCarry64 (t.readReg64 src) (offset.zeroExtend 64) false).1).advancePC = _
  rw [addWords]

private theorem body8 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 8) (bodyState base s 9) (wrapperObserve base s 8) := by
  apply stepAt e 8 (by decide) (by decide)
  change (program base).evalInst instructions[8]! (bodyState base s 8) = _
  rw [arithmetic8]
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
    evalAddSub, Copy.ARM64.subtract, shiftVal, evalLogical, execLogicalShift, execMoveWide, State.readReg,
    State.readReg64, State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem,
    State.setPState, bodyState, front, framed, frameEnd, stackAt, leftBase, rightBase, record,
    RegFile.read, RegFile.write, BitVec.add_assoc]
  all_goals first | rfl | (funext j; by_cases h : j = 11#5 <;> simp [h])

private theorem body9 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 9) (bodyState base s 10) (wrapperObserve base s 9) := by
  apply stepAt e 9 (by decide) (by decide)
  change (program base).evalInst instructions[9]! (bodyState base s 9) = _
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
    evalAddSub, Copy.ARM64.subtract, shiftVal, evalLogical, execLogicalShift, execMoveWide, State.readReg,
    State.readReg64, State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem,
    State.setPState, bodyState, front, framed, frameEnd, stackAt, leftBase, rightBase, record,
    RegFile.read, RegFile.write, BitVec.add_assoc]
  all_goals first | rfl | (funext j; by_cases h : j = 11#5 <;> simp [h])

private theorem body13 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 13) (bodyState base s 14) (wrapperObserve base s 13) := by
  apply stepAt e 13 (by decide) (by decide)
  change (program base).evalInst instructions[13]! (bodyState base s 13) = _
  rw [move13]
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
    evalAddSub, Copy.ARM64.subtract, shiftVal, evalLogical, execLogicalShift, execMoveWide, State.readReg,
    State.readReg64, State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem,
    State.setPState, bodyState, front, framed, frameEnd, stackAt, leftBase, rightBase, record,
    RegFile.read, RegFile.write, BitVec.add_assoc]
  all_goals first | rfl | (funext j; by_cases h : j = 11#5 <;> simp [h])

private theorem body14 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 14) (bodyState base s 15) (wrapperObserve base s 14) := by
  apply stepAt e 14 (by decide) (by decide)
  change (program base).evalInst instructions[14]! (bodyState base s 14) = _
  change (program base).evalInst (.addSubImm .W64 .ADD .x1 .x0 24 false) _ = _
  rw [addImm]
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
    evalAddSub, Copy.ARM64.subtract, shiftVal, evalLogical, execLogicalShift, execMoveWide, State.readReg,
    State.readReg64, State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem,
    State.setPState, bodyState, front, framed, frameEnd, stackAt, leftBase, rightBase, record,
    RegFile.read, RegFile.write, BitVec.add_assoc]
  all_goals first | rfl | (funext j; by_cases h : j = 11#5 <;> simp [h])

private theorem body15 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 15) (bodyState base s 16) (wrapperObserve base s 15) := by
  apply stepAt e 15 (by decide) (by decide)
  change (program base).evalInst instructions[15]! (bodyState base s 15) = _
  change (program base).evalInst (.addSubImm .W64 .ADD .x0 .sp 16 false) _ = _
  rw [addImm]
  simp [instructions, Program.evalInst, execInstWithSvc, execAddSubImm, execAddSubShift,
    evalAddSub, Copy.ARM64.subtract, shiftVal, evalLogical, execLogicalShift, execMoveWide, State.readReg,
    State.readReg64, State.writeReg64, State.writeReg, State.advancePC, State.setPC, State.setMem,
    State.setPState, bodyState, front, framed, frameEnd, stackAt, leftBase, rightBase, record,
    RegFile.read, RegFile.write, BitVec.add_assoc]
  all_goals first | rfl | (funext j; by_cases h : j = 11#5 <;> simp [h])

private theorem body10 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 10) (bodyState base s 11) (wrapperObserve base s 10) := by
  apply stepAt e 10 (by decide) (by decide)
  let t := bodyState base s 10
  have st : t.sp = frameEnd s := rfl
  have aligned : t.spAligned = true := bodyAlignment e (i := 10) (by decide) (by decide)
  have wp0 : t.mem.canWrite (t.sp + 16#64) 8 = true := by
    change (written s 3).canWrite (frameEnd s + 16#64) 8 = true
    rw [writtenWritable, ← show stackWord s 4 = frameEnd s + 16#64 from stackAt s 4 (by decide)]
    exact e.stackWritable 4
  have wp1 : t.mem.canWrite (t.sp + 16#64 + 8) 8 = true := by
    change (written s 3).canWrite (frameEnd s + 16#64 + 8#64) 8 = true
    rw [writtenWritable, BitVec.add_assoc]
    change s.mem.canWrite (frameEnd s + 24#64) 8 = true
    rw [← show stackWord s 5 = frameEnd s + 24#64 from stackAt s 5 (by decide)]
    exact e.stackWritable 5
  change (program base).evalInst (.stp .W64 (.gpr 12) (Reg.gpr 10) (.Offset .sp 16#64)) t = _
  rw [storePair _ _ _ _ _ aligned wp0 wp1]
  change (t.setMem ((t.mem.write64 (t.sp + 16#64) (t.readReg64 (.gpr 12))).write64
    (t.sp + 16#64 + 8#64) (t.readReg64 (Reg.gpr 10)))).advancePC = _
  rw [st, BitVec.add_assoc]
  change (t.setMem ((t.mem.write64 (frameEnd s + 16#64) (t.readReg64 (.gpr 12))).write64
    (frameEnd s + 24#64) (t.readReg64 (Reg.gpr 10)))).advancePC = _
  rw [← show stackWord s 4 = frameEnd s + 16#64 from stackAt s 4 (by decide),
    ← show stackWord s 5 = frameEnd s + 24#64 from stackAt s 5 (by decide)]
  simp [t, bodyState, front, framed, State.advancePC, State.setPC, State.setMem,
    State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
  all_goals first | rfl | (funext j; by_cases h : j = 11#5 <;> simp [h])

private theorem body11 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 11) (bodyState base s 12) (wrapperObserve base s 11) := by
  apply stepAt e 11 (by decide) (by decide)
  let t := bodyState base s 11
  have st : t.sp = frameEnd s := rfl
  have aligned : t.spAligned = true := bodyAlignment e (i := 11) (by decide) (by decide)
  have wp0 : t.mem.canWrite (t.sp + 32#64) 8 = true := by
    change (written s 5).canWrite (frameEnd s + 32#64) 8 = true
    rw [writtenWritable, ← show stackWord s 6 = frameEnd s + 32#64 from stackAt s 6 (by decide)]
    exact e.stackWritable 6
  have wp1 : t.mem.canWrite (t.sp + 32#64 + 8) 8 = true := by
    change (written s 5).canWrite (frameEnd s + 32#64 + 8#64) 8 = true
    rw [writtenWritable, BitVec.add_assoc]
    change s.mem.canWrite (frameEnd s + 40#64) 8 = true
    rw [← show stackWord s 7 = frameEnd s + 40#64 from stackAt s 7 (by decide)]
    exact e.stackWritable 7
  change (program base).evalInst (.stp .W64 (.gpr 9) (Reg.xzr) (.Offset .sp 32#64)) t = _
  rw [storePair _ _ _ _ _ aligned wp0 wp1]
  change (t.setMem ((t.mem.write64 (t.sp + 32#64) (t.readReg64 (.gpr 9))).write64
    (t.sp + 32#64 + 8#64) (t.readReg64 (Reg.xzr)))).advancePC = _
  rw [st, BitVec.add_assoc]
  change (t.setMem ((t.mem.write64 (frameEnd s + 32#64) (t.readReg64 (.gpr 9))).write64
    (frameEnd s + 40#64) (t.readReg64 (Reg.xzr)))).advancePC = _
  rw [← show stackWord s 6 = frameEnd s + 32#64 from stackAt s 6 (by decide),
    ← show stackWord s 7 = frameEnd s + 40#64 from stackAt s 7 (by decide)]
  simp [t, bodyState, front, framed, State.advancePC, State.setPC, State.setMem,
    State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
  all_goals first | rfl | (funext j; by_cases h : j = 11#5 <;> simp [h])

private theorem body12 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 12) (bodyState base s 13) (wrapperObserve base s 12) := by
  apply stepAt e 12 (by decide) (by decide)
  let t := bodyState base s 12
  have st : t.sp = frameEnd s := rfl
  have aligned : t.spAligned = true := bodyAlignment e (i := 12) (by decide) (by decide)
  have wp0 : t.mem.canWrite (t.sp + 48#64) 8 = true := by
    change (written s 7).canWrite (frameEnd s + 48#64) 8 = true
    rw [writtenWritable, ← show stackWord s 8 = frameEnd s + 48#64 from stackAt s 8 (by decide)]
    exact e.stackWritable 8
  have wp1 : t.mem.canWrite (t.sp + 48#64 + 8) 8 = true := by
    change (written s 7).canWrite (frameEnd s + 48#64 + 8#64) 8 = true
    rw [writtenWritable, BitVec.add_assoc]
    change s.mem.canWrite (frameEnd s + 56#64) 8 = true
    rw [← show stackWord s 9 = frameEnd s + 56#64 from stackAt s 9 (by decide)]
    exact e.stackWritable 9
  change (program base).evalInst (.stp .W64 (.gpr 11) (Reg.gpr 9) (.Offset .sp 48#64)) t = _
  rw [storePair _ _ _ _ _ aligned wp0 wp1]
  change (t.setMem ((t.mem.write64 (t.sp + 48#64) (t.readReg64 (.gpr 11))).write64
    (t.sp + 48#64 + 8#64) (t.readReg64 (Reg.gpr 9)))).advancePC = _
  rw [st, BitVec.add_assoc]
  change (t.setMem ((t.mem.write64 (frameEnd s + 48#64) (t.readReg64 (.gpr 11))).write64
    (frameEnd s + 56#64) (t.readReg64 (Reg.gpr 9)))).advancePC = _
  rw [← show stackWord s 8 = frameEnd s + 48#64 from stackAt s 8 (by decide),
    ← show stackWord s 9 = frameEnd s + 56#64 from stackAt s 9 (by decide)]
  simp [t, bodyState, front, framed, State.advancePC, State.setPC, State.setMem,
    State.readReg64, State.writeReg64, State.setPState, RegFile.read, RegFile.write, BitVec.add_assoc]
  all_goals first | rfl | (funext j; by_cases h : j = 11#5 <;> simp [h])

private theorem body16 {base : Address} {s : State} (e : Entry base s) :
    LocalStep base (bodyState base s 16) (calleeInput base s) (wrapperObserve base s 16) := by
  apply stepAt e 16 (by decide) (by decide)
  change (program base).evalInst instructions[16]! (bodyState base s 16) = _
  rw [callCompare base _ rfl]
  rfl

theorem prefixAndCall {base : Address} {s : State} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) :
    LocalRun base s (([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16] : List Site).map
      (wrapperObserve base s)) (calleeInput base s) := by
  have frontRun := prefixRun e
  have pc : nextPC base s = pcAt base 6 := if_neg (Nat.not_lt.mpr small)
  rw [pc] at frontRun
  have start : (front base s 5).setPC (pcAt base 6) = bodyState base s 6 := rfl
  rw [start] at frontRun
  have rest := LocalRun.next (body6 e) (.next (body7 e) (.next (body8 e) (.next (body9 e)
    (.next (body10 e) (.next (body11 e) (.next (body12 e) (.next (body13 e)
    (.next (body14 e) (.next (body15 e) (.next (body16 e) (.done _)))))))))))
  have append {a b c : State} {f g : List Event} (left : LocalRun base a f b)
      (right : LocalRun base b g c) : LocalRun base a (f ++ g) c := by
    induction left with
    | done => exact right
    | next head _ later => exact .next head (later right)
  exact append frontRun rest

end Libp2p.MsIs.ARM64
