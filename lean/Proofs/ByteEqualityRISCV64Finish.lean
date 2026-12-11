import Proofs.ByteEqualityRISCV64Setup

namespace Libp2p.ByteEquality.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Word DataAccess)
open Libp2p.VarintPut.RISCV64 (patchWord)

theorem finishLog {p : Placement} {base : Address} {inputs : List Region} {output : Region}
    {i j : Index} {s t : Machine} {status : Word} (exit : Exit i j status)
    (run : LocalRun p base inputs output [i, j] s t) :
    LocalLog p base inputs output [i, j] ([i, j].map fun k => (sitePC base k, [])) s t := by
  have cleanI (u : Machine) : accessAt u i = [] := by cases exit <;> rfl
  have cleanJ (u : Machine) : accessAt u j = [] := by cases exit <;> rfl
  refine ⟨run, ?_⟩
  cases run with
  | step first rest =>
    cases rest with
    | step second done =>
      cases done
      have one := (LocalLog.single first (cleanI _)).observed
      have two := (LocalLog.single second (cleanJ _)).observed
      exact one.append two

theorem Frame.reject {p : Placement} {base target : Address} {s t : Machine}
    {inputs : List Region} {output : Region} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base 32)) (link : t.regs.get? .x1 = some target)
    (even : Sail.BitVec.access target 0 = 0#1) :
    ∃ u, LocalLog p base inputs output rejectSites (rejectEvents base) t u ∧
      Frame p output s u ∧ u.regs.get? .PC = some target ∧
      GPR.descriptor.get u = some 1 ∧ u.mem = t.mem := by
  obtain ⟨u, run, framed, returned, status, mem⟩ := frame.finish boundary code .reject pc link even
  exact ⟨u, finishLog .reject run, framed, returned, status, mem⟩

set_option maxHeartbeats 2400000 in
theorem Frame.succeed {p : Placement} {base out target : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {diff : Word} (frame : Frame p output s t)
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : t.regs.get? .PC = some (sitePC base 16)) (link : s.regs.get? .x1 = some target)
    (result : s.regs.get? .x13 = some out) (even : Sail.BitVec.access target 0 = 0#1)
    (outSpan : Span output out 8) (aligned : out.toNat % 8 = 0)
    (count : GPR.sourceOffset.get t = some 0) (accumulator : GPR.mode.get t = some diff) :
    ∃ u, LocalLog p base inputs output successSites (successEvents base out) t u ∧
      Frame p output s u ∧ u.regs.get? .PC = some target ∧ GPR.descriptor.get u = some 0 ∧
      u.mem = (Libp2p.VarintPut.RISCV64.patchWord t (p.physical out) (if diff = 0 then 1 else 0)).mem ∧
      GPR.count.get u = some 0 ∧ GPR.destOffset.get u = some 0 ∧ GPR.mode.get u = some 0 := by
  let a := branchState base 16 25 t
  obtain ⟨branch, frameBranch⟩ := frame.branchCompareZero boundary code pc (left := .sourceOffset) .loopExit count
  have stepA : LocalAt p base inputs output 16 t a := by simpa [testedState, a] using branch
  have frameA : Frame p output s a := by simpa [testedState, a] using frameBranch
  have modeA : GPR.mode.get a = some diff := by
    simpa [a, branchState, Libp2p.ByteEquality.RISCV64.staged, GPR.getPC, GPR.getNext] using accumulator
  let word : Word := if diff = 0 then 1 else 0
  let b := linearState base 25 .mode word a
  obtain ⟨stepB, frameB⟩ := frameA.result boundary code (read_put _ _ _) modeA
  have pcB : b.regs.get? .PC = some (sitePC base 26) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have addrB : b.regs.get? .x13 = some out := (frameB.stable.1.registers .x13 rfl).trans result
  let c := Discv5.RISCV64.LinuxRAM.put (Libp2p.VarintPut.RISCV64.patchWord (Libp2p.ByteEquality.RISCV64.staged base 26 b) (p.physical out) word) .PC (sequentialTarget base 26)
  have stepC := (frameB.context boundary code).localWordStore boundary pcB addrB (linearGet ..) outSpan aligned
  have frameC : Frame p output s c :=
    (Frame.patchWord boundary (frameB.staged base 26) out word outSpan).put .PC _ rfl
  have pcC : c.regs.get? .PC = some (sitePC base 27) := by
    unfold c
    rw [read_put, sequentialTarget, sitePC, sitePC, BitVec.add_assoc]
    rfl
  have accessC : accessAt b 26 = [⟨out, 8, true⟩] := by
    change (match (rX_bits (.Regidx 13)).run b with
      | .ok v _ => [DataAccess.mk (v + 0) 8 true] | .error _ _ => []) = _
    erw [readOutput addrB]
    simp
  let d := linearState base 27 .count 0 c
  obtain ⟨stepD, frameD⟩ := frameC.literal boundary code pcC (dst := .count) .clearLeft rfl
  have pcD : d.regs.get? .PC = some (sitePC base 28) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  let e := linearState base 28 .destOffset 0 d
  obtain ⟨stepE, frameE⟩ := frameD.literal boundary code pcD (dst := .destOffset) .clearRight rfl
  have pcE : e.regs.get? .PC = some (sitePC base 29) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  let f := linearState base 29 .mode 0 e
  obtain ⟨stepF, frameF⟩ := frameE.literal boundary code pcE (dst := .mode) .clearDifference rfl
  have pcF : f.regs.get? .PC = some (sitePC base 30) := linearPC
    (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
  have linkF := (frameF.stable.1.registers .x1 rfl).trans link
  obtain ⟨u, tail, framed, returned, status, mem⟩ := frameF.finish boundary code .success pcF linkF even
  have tailLog := finishLog .success tail
  have scratch {r : GPR} (kept : r ≠ .descriptor) : r.get u = r.get f := by
    cases tail with
    | step first rest =>
      cases rest with
      | step second done =>
        cases done
        have one := first.1
        have two := second.1
        have specOne := (frameF.context boundary code).localLiteral boundary pcF
          (dst := .descriptor) Immediate.success
        have middleEq := (one.unique specOne.1).2
        cases middleEq
        have frameMid := frameF.linear base 30 .descriptor 0 rfl
        have pcMid : (linearState base 30 .descriptor 0 f).regs.get? .PC = some (sitePC base 31) :=
          linearPC (by rw [sequentialTarget, sitePC, sitePC, BitVec.add_assoc]; rfl)
        have linkMid := (frameMid.stable.1.registers .x1 rfl).trans link
        have specTwo := (frameMid.context boundary code).localReturn boundary pcMid Return.success linkMid even
        have resultEq := (two.unique specTwo.1).2
        rw [resultEq]
        simp only [GPR.getPC, GPR.getNext, Libp2p.ByteEquality.RISCV64.staged]
        exact linearOther kept ..
  refine ⟨u, ?_, framed, returned, status, mem, ?_, ?_, ?_⟩
  · exact (LocalLog.single stepA (show accessAt t 16 = [] from rfl)).append
      ((LocalLog.single stepB (show accessAt a 25 = [] from rfl)).append
      ((LocalLog.single stepC accessC).append
      ((LocalLog.single stepD (show accessAt c 27 = [] from rfl)).append
      ((LocalLog.single stepE (show accessAt d 28 = [] from rfl)).append
      ((LocalLog.single stepF (show accessAt e 29 = [] from rfl)).append tailLog)))))
  · rw [scratch (by decide : GPR.count ≠ .descriptor), linearOther (by decide : GPR.count ≠ .mode),
        linearOther (by decide : GPR.count ≠ .destOffset)]
    exact linearGet ..
  · rw [scratch (by decide : GPR.destOffset ≠ .descriptor), linearOther (by decide : GPR.destOffset ≠ .mode)]
    exact linearGet ..
  · rw [scratch (by decide : GPR.mode ≠ .descriptor)]
    exact linearGet ..

end Libp2p.ByteEquality.RISCV64
