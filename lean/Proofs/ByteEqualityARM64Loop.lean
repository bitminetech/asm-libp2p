import Proofs.ByteEqualityARM64Steps

namespace Libp2p.ByteEquality.ARM64

open Arm64

def loopSites : List Site := [18, 19, 20, 21, 22, 23, 24]

def loopEvents (base left right : Address) : List Event :=
  [(pcAt base 18, []), (pcAt base 19, [⟨left, 1, false⟩]),
   (pcAt base 20, [⟨right, 1, false⟩]), (pcAt base 21, []),
   (pcAt base 22, []), (pcAt base 23, []), (pcAt base 24, [])]

set_option linter.unusedSimpArgs false in
theorem loopPass {base : Address} {s : State}
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 18) (more : s.readReg64 x6 ≠ 0#64)
    (normalized : s.readReg64 x7 = ((s.readReg64 x7).truncate 8).zeroExtend 64)
    (left : s.mem.canRead (s.readReg64 .x1) 1 = true)
    (right : s.mem.canRead (s.readReg64 .x2) 1 = true) :
    ∃ t, Run base loopSites (loopEvents base (s.readReg64 .x1) (s.readReg64 .x2)) s t ∧
      t.pc = pcAt base 18 ∧ t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x1 = s.readReg64 .x1 + 1 ∧
      t.readReg64 .x2 = s.readReg64 .x2 + 1 ∧
      t.readReg64 x6 = s.readReg64 x6 - 1 ∧
      t.readReg64 x7 = (((s.readReg64 x7).truncate 8 |||
        (s.mem.read8 (s.readReg64 .x1) ^^^ s.mem.read8 (s.readReg64 .x2))).zeroExtend 64) ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x3 = s.readReg64 .x3 ∧
      t.readReg64 .lr = s.readReg64 .lr ∧ t.pstate = s.pstate := by
  let lhs := s.mem.read8 (s.readReg64 .x1)
  let rhs := s.mem.read8 (s.readReg64 .x2)
  let u := s.advancePC
  let v := ((u.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg64 x8 (lhs.zeroExtend 64)).advancePC
  let w := ((v.writeReg64 .x2 (s.readReg64 .x2 + 1)).writeReg64 x9 (rhs.zeroExtend 64)).advancePC
  let x := (w.writeReg64 x8 ((lhs ^^^ rhs).zeroExtend 64)).advancePC
  let value := ((s.readReg64 x7).truncate 8 ||| (lhs ^^^ rhs)).zeroExtend 64
  let y := (x.writeReg64 x7 value).advancePC
  let z := (y.writeReg64 x6 (s.readReg64 x6 - 1)).advancePC
  let t := z.setPC (pcAt base 18)
  have pcU : u.pc = pcAt base 19 := by
    dsimp [u, State.advancePC]
    rw [entry]
    simp only [pcAt, BitVec.add_assoc]
    rfl
  have pcV : v.pc = pcAt base 20 := by
    change u.pc + 4 = _
    rw [pcU]; simp only [pcAt, BitVec.add_assoc]; rfl
  have pcW : w.pc = pcAt base 21 := by
    change v.pc + 4 = _
    rw [pcV]; simp only [pcAt, BitVec.add_assoc]; rfl
  have pcX : x.pc = pcAt base 22 := by
    change w.pc + 4 = _
    rw [pcW]; simp only [pcAt, BitVec.add_assoc]; rfl
  have pcY : y.pc = pcAt base 23 := by
    change x.pc + 4 = _
    rw [pcX]; simp only [pcAt, BitVec.add_assoc]; rfl
  have pcZ : z.pc = pcAt base 24 := by
    change y.pc + 4 = _
    rw [pcY]; simp only [pcAt, BitVec.add_assoc]; rfl
  have head : Run base [18] [(s.pc, accessAt s 18)] s u := by
    refine single 18 image live entry ?_
    change (if s.readReg64 x6 == 0#64 then s.setPC (s.pc + 28) else s.advancePC) = _
    simp [more, u]
  have loadA : Run base [19] [(u.pc, accessAt u 19)] u v :=
    single 19 image live pcU (loadLeft base u left)
  have loadB : Run base [20] [(v.pc, accessAt v 20)] v w :=
    single 20 image live pcV (loadRight base v right)
  have combine : Run base [21] [(w.pc, accessAt w 21)] w x := by
    refine single 21 image live pcW ?_
    change (program base).evalInst (.logicalShift .W32 .EOR x8 x8 x9 .LSL 0) w = x
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, shiftVal, shift32,
      w, v, u, x, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      State.advancePC, State.readReg32, State.writeReg32, BitVec.truncate, BitVec.zeroExtend,
      evalLogical, RegFile.read, RegFile.write, x8, x9, lhs, rhs,
      BitVec.setWidth_xor, BitVec.setWidth_setWidth]
  have accSmall : (s.readReg64 x7).zeroExtend 32 =
      ((s.readReg64 x7).truncate 8).zeroExtend 32 := by
    have h := congrArg (BitVec.setWidth 32) normalized
    simpa only [BitVec.zeroExtend, BitVec.truncate, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64)] using h
  have accumulate : Run base [22] [(x.pc, accessAt x 22)] x y := by
    refine single 22 image live pcX ?_
    change (program base).evalInst (.logicalShift .W32 .ORR x7 x7 x8 .LSL 0) x = y
    simp [Program.evalInst, execInstWithSvc, execLogicalShift, shiftVal, shift32,
      x, w, v, u, y, State.readReg64, State.writeReg64, State.readReg, State.writeReg,
      State.advancePC, State.readReg32, State.writeReg32, BitVec.truncate, BitVec.zeroExtend,
      evalLogical, RegFile.read, RegFile.write, x7, x8, x9, value, lhs, rhs,
      BitVec.setWidth_or, BitVec.setWidth_setWidth]
    have widened := congrArg (BitVec.setWidth 64) accSmall
    change BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.regs 7#5)) =
        BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 8 (s.regs.regs 7#5))) at widened
    rw [widened, BitVec.setWidth_setWidth (by decide : ¬ (32 < 8 ∧ 32 < 64))]
  have decrement : Run base [23] [(y.pc, accessAt y 23)] y z :=
    single 23 image live pcY (countDec base y)
  have back : Run base [24] [(z.pc, accessAt z 24)] z t := by
    refine single 24 image live pcZ ?_
    change z.setPC (z.pc + 18446744073709551592#64) = t
    rw [pcZ]
    simp only [t, pcAt, BitVec.add_assoc]
    rfl
  have whole := head.trans (loadA.trans (loadB.trans (combine.trans (accumulate.trans (decrement.trans back)))))
  refine ⟨t, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simpa only [loopSites, loopEvents, entry, pcU, pcV, pcW, pcX, pcY, pcZ,
      accessAt, instructions, List.cons_append, List.nil_append] using whole

def byteAt (mem : Memory) (origin : Address) (i : Nat) : BitVec 8 :=
  mem.read8 (origin + BitVec.ofNat 64 i)

def repeatEvents (base left right : Address) (start : Nat) : Nat → List Event
  | 0 => []
  | n + 1 =>
    loopEvents base (left + BitVec.ofNat 64 start) (right + BitVec.ofNat 64 start) ++
      repeatEvents base left right (start + 1) n

theorem repeatPass {base originL originR : Address} {s : State} (start n : Nat)
    (image : ImageLoaded base s.mem) (live : s.status = .Running)
    (entry : s.pc = pcAt base 18) (enough : n ≤ (s.readReg64 x6).toNat)
    (ptrL : s.readReg64 .x1 = originL + BitVec.ofNat 64 start)
    (ptrR : s.readReg64 .x2 = originR + BitVec.ofNat 64 start)
    (acc : s.readReg64 x7 =
      (prefixDifference (byteAt s.mem originL) (byteAt s.mem originR) start).zeroExtend 64)
    (left : ∀ i < n, s.mem.canRead (originL + BitVec.ofNat 64 (start + i)) 1 = true)
    (right : ∀ i < n, s.mem.canRead (originR + BitVec.ofNat 64 (start + i)) 1 = true) :
    ∃ t, Run base ((List.replicate n loopSites).flatten)
        (repeatEvents base originL originR start n) s t ∧
      t.pc = pcAt base 18 ∧ t.mem = s.mem ∧ t.status = s.status ∧
      t.readReg64 .x1 = originL + BitVec.ofNat 64 (start + n) ∧
      t.readReg64 .x2 = originR + BitVec.ofNat 64 (start + n) ∧
      (t.readReg64 x6).toNat = (s.readReg64 x6).toNat - n ∧
      t.readReg64 x7 =
        (prefixDifference (byteAt s.mem originL) (byteAt s.mem originR) (start + n)).zeroExtend 64 ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ t.readReg64 .x3 = s.readReg64 .x3 ∧
      t.readReg64 .lr = s.readReg64 .lr ∧ t.pstate = s.pstate := by
  induction n generalizing start s with
  | zero =>
    exact ⟨s, .done s, entry, rfl, rfl, ptrL, ptrR, rfl, acc, rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    have nonzero : s.readReg64 x6 ≠ 0#64 := by
      intro empty
      rw [empty] at enough
      change n + 1 ≤ 0 at enough
      omega
    have normal : s.readReg64 x7 = ((s.readReg64 x7).truncate 8).zeroExtend 64 := by
      rw [acc]
      simp
    have leftFirst : s.mem.canRead (s.readReg64 .x1) 1 = true := by
      rw [ptrL]
      simpa only [Nat.add_zero] using left 0 (by omega)
    have rightFirst : s.mem.canRead (s.readReg64 .x2) 1 = true := by
      rw [ptrR]
      simpa only [Nat.add_zero] using right 0 (by omega)
    obtain ⟨next, first, nextPC, mem, status, lptr, rptr, remaining, diff, job, out, link, flags⟩ :=
      loopPass image live entry nonzero normal leftFirst rightFirst
    have shortened : (next.readReg64 x6).toNat = (s.readReg64 x6).toNat - 1 := by
      rw [remaining]
      exact Libp2p.Copy.subtraction_nat (s.readReg64 x6) 1 (by change 1 ≤ _; omega)
    have leftPtr : next.readReg64 .x1 = originL + BitVec.ofNat 64 (start + 1) := by
      rw [lptr, ptrL, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have rightPtr : next.readReg64 .x2 = originR + BitVec.ofNat 64 (start + 1) := by
      rw [rptr, ptrR, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have accumulator : next.readReg64 x7 =
        (prefixDifference (byteAt next.mem originL) (byteAt next.mem originR) (start + 1)).zeroExtend 64 := by
      rw [mem, diff, acc, ptrL, ptrR, prefixDifference, byteAt, byteAt]
      simp
    have leftRest i (inside : i < n) :
        next.mem.canRead (originL + BitVec.ofNat 64 (start + 1 + i)) 1 = true := by
      rw [mem, show start + 1 + i = start + (i + 1) by omega]
      exact left (i + 1) (by omega)
    have rightRest i (inside : i < n) :
        next.mem.canRead (originR + BitVec.ofNat 64 (start + 1 + i)) 1 = true := by
      rw [mem, show start + 1 + i = start + (i + 1) by omega]
      exact right (i + 1) (by omega)
    obtain ⟨t, tail, atLoop, finalMem, finalStatus, lEnd, rEnd, count, finalAcc, finalJob,
      finalOut, finalLink, finalFlags⟩ :=
      ih (start + 1) (mem ▸ image) (status.trans live) nextPC (by rw [shortened]; omega)
        leftPtr rightPtr accumulator leftRest rightRest
    refine ⟨t, ?_, atLoop, finalMem.trans mem, finalStatus.trans status, ?_, ?_, ?_, ?_,
      finalJob.trans job, finalOut.trans out, finalLink.trans link, finalFlags.trans flags⟩
    · rw [ptrL, ptrR] at first
      exact first.trans tail
    · rwa [show start + (n + 1) = start + 1 + n by omega]
    · rwa [show start + (n + 1) = start + 1 + n by omega]
    · rw [count, shortened]
      omega
    · rwa [mem, show start + 1 + n = start + (n + 1) by omega] at finalAcc

end Libp2p.ByteEquality.ARM64
