import Proofs.ShellAddressARM64Path

namespace Libp2p.ShellAddress.ARM64
open Arm64
open ShellSockaddr (Layout familyPrefix)
open ShellSockaddr.ARM64 (Addr observe accessGranted)
open ShellRoom.ARM64 (read_write_gpr read_advance read_flags read_setPC read_setMem)
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def extentPath (extent : BitVec 32) : List Nat :=
  if extent == 16 then [0,1,2] else [0,1,2,3,4]

def extentTarget (extent : BitVec 32) : Nat :=
  if extent == 16 then 16 else if extent == 28 then 5 else 31

theorem validateExtent {layout : Layout} {base : Addr} {s : State} (e : Entry layout base s) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.pc = base + BitVec.ofNat 64 (4 * extentTarget (value s).extent) ∧
      Traverses layout base s (extentPath (value s).extent) s t := by
  let n := (value s).extent
  let t1 := (s.writeReg64 x9 (n.setWidth 64)).advancePC
  let t2 := (t1.setPState (compare32 n 16)).advancePC
  have h1 : Stable s t1 := ((Stable.refl s).writeReg 9 _ (by decide)).advance
  have h2 : Stable s t2 := (h1.flags _).advance
  have pc0 : s.pc = base + BitVec.ofNat 64 (4 * 0) := by simpa using e.pc
  have pc1 := nextPC base _ 0 pc0
  have pc2 := nextPC base _ 1 pc1
  have one : s.mem.canRead (s.readReg64 .x1 + 0) 4 = true := by simpa using e.extentRead
  have step0 : Site layout base s s t1 0 := by
    apply onSite e (Stable.refl s) 0 pc0
    · simpa [accessGranted, observe, inst, instructions, evalAddrMode] using one
    · simpa [t1, n, value, BitVec.add_zero] using read32 (program layout base) s .x1 x9 0 (by decide) one
    · simp [observe, inst, instructions, eventAt, evalAddrMode, pc0]
  have step1 : Site layout base s t1 t2 1 := by
    apply onSite e h1 1 pc1
    · rfl
    · change (program layout base).evalInst (.addSubImm .W32 .SUBS .xzr x9 16 false) t1 = t2
      rw [cmpImmediate]
      simp [t2, t1, x9, read_write_gpr, read_advance, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    · exact congrArg (fun pc : Addr => (pc, [])) pc1
  by_cases is4 : n = 16
  · let t := t2.setPC (t2.pc + 56)
    have step2 : Site layout base s t2 t 2 := by
      apply onSite e h2 2 pc2
      · rfl
      · change (program layout base).evalInst (.bCond .EQ 56) t2 = t
        rw [branchEq, show t2.pstate = compare32 n 16 from rfl, compare32_zero, is4]
        rfl
      · exact congrArg (fun pc : Addr => (pc, [])) pc2
    refine ⟨t, h2.jump _, rfl, ?_, ?_, ?_⟩
    · simp [t, t2, t1, x9, read_setPC, read_flags, read_advance, read_write_gpr, Reg.x0]
    · change t2.pc + 56 = _
      rw [show t2.pc = _ from pc2]
      simp [extentTarget, ← show n = (value s).extent from rfl, is4, BitVec.add_assoc]
    · simpa [extentPath, ← show n = (value s).extent from rfl, is4, beq_iff_eq] using
        Traverses.cons step0 (Traverses.cons step1 (Traverses.cons step2 (Traverses.nil layout base s t)))
  · let t3 := t2.advancePC
    let t4 := (t3.setPState (compare32 n 28)).advancePC
    have h3 := h2.advance
    have h4 := (h3.flags (compare32 n 28)).advance
    have pc3 := nextPC base _ 2 pc2
    have pc4 := nextPC base _ 3 pc3
    have step2 : Site layout base s t2 t3 2 := by
      apply onSite e h2 2 pc2
      · rfl
      · change (program layout base).evalInst (.bCond .EQ 56) t2 = t3
        rw [branchEq, show t2.pstate = compare32 n 16 from rfl, compare32_zero]
        change ¬n = 16 at is4
        rw [show (n == 16) = false from by simpa using is4]
        rfl
      · exact congrArg (fun pc : Addr => (pc, [])) pc2
    have step3 : Site layout base s t3 t4 3 := by
      apply onSite e h3 3 pc3
      · rfl
      · change (program layout base).evalInst (.addSubImm .W32 .SUBS .xzr x9 28 false) t3 = t4
        rw [cmpImmediate]
        simp [t4, t3, t2, t1, x9, read_write_gpr, read_advance, read_flags,
          BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
      · exact congrArg (fun pc : Addr => (pc, [])) pc3
    let t := if n == 28 then t4.advancePC else t4.setPC (t4.pc + 108)
    have step4 : Site layout base s t4 t 4 := by
      apply onSite e h4 4 pc4
      · rfl
      · change (program layout base).evalInst (.bCond .NE 108) t4 = t
        rw [branchNe, show t4.pstate = compare32 n 28 from rfl, compare32_zero]
        unfold t
        by_cases k : n = 28 <;> simp [k, beq_iff_eq]
      · exact congrArg (fun pc : Addr => (pc, [])) pc4
    refine ⟨t, ?_, ?_, ?_, ?_, ?_⟩
    · unfold t
      split
      · exact h4.advance
      · exact h4.jump _
    · unfold t
      split <;> rfl
    · unfold t
      split <;> simp [t4, t3, t2, t1, x9, read_setPC, read_flags, read_advance, read_write_gpr, Reg.x0]
    · unfold t extentTarget
      simp only [← show n = (value s).extent from rfl, beq_iff_eq, if_neg is4]
      by_cases is6 : n = 28
      · simp only [is6, ↓reduceIte, beq_self_eq_true]
        exact nextPC base _ 4 pc4
      · have no : (n == 28) = false := by simpa using is6
        simp only [no, Bool.false_eq_true, ↓reduceIte, if_neg is6]
        change t4.pc + 108 = _
        rw [show t4.pc = _ from pc4, BitVec.add_assoc]
        rfl
    · change Traverses layout base s (extentPath n) s t
      unfold extentPath
      rw [show (n == 16) = false from by simpa using is4]
      exact Traverses.cons step0 (Traverses.cons step1 (Traverses.cons step2
          (Traverses.cons step3 (Traverses.cons step4 (Traverses.nil layout base s t)))))


private theorem eqWiden (x y : BitVec 16) : (x.setWidth 32 == y.setWidth 32) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have narrow := congrArg (fun a : BitVec 32 => a.setWidth 16) h
    simpa [BitVec.setWidth_setWidth_of_le _ (by decide : 16 ≤ 32)] using narrow
  · intro h
    rw [h]

theorem validateHeaderV4 {layout : Layout} {base : Addr} {s a : State}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (src : a.readReg64 .x0 = s.readReg64 .x0) (extent : (value s).extent = 16)
    (pc : a.pc = base + BitVec.ofNat 64 (4 * 16)) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if (value s).header == familyPrefix layout false then 20 else 31)) ∧
      Traverses layout base s [16,17,18,19] a t := by
  let head := (value s).header
  let family := familyPrefix layout false
  let b := (a.writeReg64 x9 (head.setWidth 64)).advancePC
  let c := (b.writeReg64 x10 (family.setWidth 64)).advancePC
  let d := (c.setPState (compare32 (head.setWidth 32) (family.setWidth 32))).advancePC
  let t := if head == family then d.advancePC else d.setPC (d.pc + 48)
  have hB : Stable s b := (h.writeReg 9 _ (by decide)).advance
  have hC : Stable s c := (hB.writeReg 10 _ (by decide)).advance
  have hD : Stable s d := (hC.flags _).advance
  have pcB : b.pc = _ := nextPC base a 16 pc
  have pcC : c.pc = _ := nextPC base b 17 pcB
  have pcD : d.pc = _ := nextPC base c 18 pcC
  have grant : a.mem.canRead (a.readReg64 .x0 + 0) 2 = true := by
    rw [src]
    exact h.readGrant e 0 2 (by change 2 ≤ (value s).extent.toNat; rw [extent]; decide)
  have stepA : Site layout base s a b 16 := by
    apply onSite e h 16 pc
    · change accessGranted a (.ldr .W32 .H16 false x9 (.Offset .x0 0))
      simpa [accessGranted, observe, evalAddrMode] using grant
    · simpa [b, head, value, BitVec.add_zero, src, mem] using
        read16 (program layout base) a .x0 x9 0 (by decide) grant
    · change observe a (.ldr .W32 .H16 false x9 (.Offset .x0 0)) = eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) 16
      simp [observe, eventAt, evalAddrMode, pc, src]
  have stepB : Site layout base s b c 17 := by
    apply onSite e hB 17 pcB
    · cases layout <;> rfl
    · change (program layout base).evalInst (.moveWide .W32 .MOVZ x10 family 0) b = c
      exact ShellSockaddr.ARM64.move32 _ _ _ _
    · cases layout <;> exact congrArg (fun p : Addr => (p, [])) pcB
  have stepC : Site layout base s c d 18 := by
    apply onSite e hC 18 pcC
    · rfl
    · change (program layout base).evalInst (.addSubShift .W32 .SUBS .xzr x9 x10 .LSL 0) c = d
      rw [cmpRegister]
      simp [d, c, b, x9, x10, read_advance, read_write_gpr,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    · exact congrArg (fun p : Addr => (p, [])) pcC
  have stepD : Site layout base s d t 19 := by
    apply onSite e hD 19 pcD
    · rfl
    · change (program layout base).evalInst (.bCond .NE 48) d = t
      rw [branchNe, show d.pstate = compare32 (head.setWidth 32) (family.setWidth 32) from rfl, compare32_zero, eqWiden]
      unfold t
      by_cases k : head = family <;> simp [k, beq_iff_eq]
    · exact congrArg (fun p : Addr => (p, [])) pcD
  refine ⟨t, ?_, ?_, ?_, ?_,
    Traverses.cons stepA (Traverses.cons stepB (Traverses.cons stepC (Traverses.cons stepD (.nil _ _ _ _))))⟩
  · unfold t
    split
    · exact hD.advance
    · exact hD.jump _
  · unfold t
    split <;> exact mem
  · unfold t
    split <;> simpa [d, c, b, x9, x10, Reg.x0, read_advance, read_flags, read_setPC, read_write_gpr] using src
  · change t.pc = base + BitVec.ofNat 64 (4 * (if head == family then 20 else 31))
    unfold t
    by_cases hit : head = family
    · simp only [hit, beq_self_eq_true, ↓reduceIte]
      exact nextPC base d 19 pcD
    · rw [show (head == family) = false from by simpa using hit]
      change d.pc + 48 = _
      rw [pcD, BitVec.add_assoc]
      rfl

theorem validateHeaderV6 {layout : Layout} {base : Addr} {s a : State}
    (e : Entry layout base s) (h : Stable s a) (mem : a.mem = s.mem)
    (src : a.readReg64 .x0 = s.readReg64 .x0) (extent : (value s).extent = 28)
    (pc : a.pc = base + BitVec.ofNat 64 (4 * 5)) :
    ∃ t, Stable s t ∧ t.mem = s.mem ∧ t.readReg64 .x0 = s.readReg64 .x0 ∧
      t.pc = base + BitVec.ofNat 64 (4 * (if (value s).header == familyPrefix layout true then 9 else 31)) ∧
      Traverses layout base s [5,6,7,8] a t := by
  let head := (value s).header
  let family := familyPrefix layout true
  let b := (a.writeReg64 x9 (head.setWidth 64)).advancePC
  let c := (b.writeReg64 x10 (family.setWidth 64)).advancePC
  let d := (c.setPState (compare32 (head.setWidth 32) (family.setWidth 32))).advancePC
  let t := if head == family then d.advancePC else d.setPC (d.pc + 92)
  have hB : Stable s b := (h.writeReg 9 _ (by decide)).advance
  have hC : Stable s c := (hB.writeReg 10 _ (by decide)).advance
  have hD : Stable s d := (hC.flags _).advance
  have pcB : b.pc = _ := nextPC base a 5 pc
  have pcC : c.pc = _ := nextPC base b 6 pcB
  have pcD : d.pc = _ := nextPC base c 7 pcC
  have grant : a.mem.canRead (a.readReg64 .x0 + 0) 2 = true := by
    rw [src]
    exact h.readGrant e 0 2 (by change 2 ≤ (value s).extent.toNat; rw [extent]; decide)
  have stepA : Site layout base s a b 5 := by
    apply onSite e h 5 pc
    · change accessGranted a (.ldr .W32 .H16 false x9 (.Offset .x0 0))
      simpa [accessGranted, observe, evalAddrMode] using grant
    · simpa [b, head, value, BitVec.add_zero, src, mem] using
        read16 (program layout base) a .x0 x9 0 (by decide) grant
    · change observe a (.ldr .W32 .H16 false x9 (.Offset .x0 0)) = eventAt base (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) 5
      simp [observe, eventAt, evalAddrMode, pc, src]
  have stepB : Site layout base s b c 6 := by
    apply onSite e hB 6 pcB
    · cases layout <;> rfl
    · change (program layout base).evalInst (.moveWide .W32 .MOVZ x10 family 0) b = c
      exact ShellSockaddr.ARM64.move32 _ _ _ _
    · cases layout <;> exact congrArg (fun p : Addr => (p, [])) pcB
  have stepC : Site layout base s c d 7 := by
    apply onSite e hC 7 pcC
    · rfl
    · change (program layout base).evalInst (.addSubShift .W32 .SUBS .xzr x9 x10 .LSL 0) c = d
      rw [cmpRegister]
      simp [d, c, b, x9, x10, read_advance, read_write_gpr,
        BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)]
    · exact congrArg (fun p : Addr => (p, [])) pcC
  have stepD : Site layout base s d t 8 := by
    apply onSite e hD 8 pcD
    · rfl
    · change (program layout base).evalInst (.bCond .NE 92) d = t
      rw [branchNe, show d.pstate = compare32 (head.setWidth 32) (family.setWidth 32) from rfl, compare32_zero, eqWiden]
      unfold t
      by_cases k : head = family <;> simp [k, beq_iff_eq]
    · exact congrArg (fun p : Addr => (p, [])) pcD
  refine ⟨t, ?_, ?_, ?_, ?_,
    Traverses.cons stepA (Traverses.cons stepB (Traverses.cons stepC (Traverses.cons stepD (.nil _ _ _ _))))⟩
  · unfold t
    split
    · exact hD.advance
    · exact hD.jump _
  · unfold t
    split <;> exact mem
  · unfold t
    split <;> simpa [d, c, b, x9, x10, Reg.x0, read_advance, read_flags, read_setPC, read_write_gpr] using src
  · change t.pc = base + BitVec.ofNat 64 (4 * (if head == family then 9 else 31))
    unfold t
    by_cases hit : head = family
    · simp only [hit, beq_self_eq_true, ↓reduceIte]
      exact nextPC base d 8 pcD
    · rw [show (head == family) = false from by simpa using hit]
      change d.pc + 92 = _
      rw [pcD, BitVec.add_assoc]
      rfl

end Libp2p.ShellAddress.ARM64
