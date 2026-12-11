import Proofs.ByteComparisonRISCV64Certified

namespace Libp2p.ByteComparison.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.Copy.RISCV64 (GPR Event)
open ByteEquality.RISCV64 (expectedStatus descriptorWord)
open Libp2p.VarintPut.RISCV64 (patchWord)

def Result (p : Placement) (base job left right out sp ra : Address) (s u : Machine) : Prop :=
  u.regs.get? .x10 = some (expectedStatus (outcome p s job left right)) ∧
  u.mem = expectedMemory p out (saveLinkState p base sp ra s) (outcome p s job left right)

def ABI (p : Placement) (sp ra : Address) (s u : Machine) : Prop :=
  u.regs.get? .PC = some ra ∧ u.regs.get? .x1 = some ra ∧ u.regs.get? .x2 = some sp ∧ Stable p s u

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
theorem finish {p : Placement} {base job left right out sp ra : Address}
    {inputs : List Region} {s t : Machine} (e : Entry p base job left right out sp ra inputs s)
    (frame : Frame p (writeRegions sp out) s t) (pc : t.regs.get? .PC = some (sitePC base 21))
    (pointer : t.regs.get? .x2 = some (sp + (-16))) (result : Result p base job left right out sp ra s t) :
    ∃ events u, Certified p base job left right out sp ra inputs events t u ∧ ABI p sp ra s u ∧
      Frame p (writeRegions sp out) s u ∧ Result p base job left right out sp ra s u := by
  have outside (phys : Address) (apart : ¬ByteEquality.RISCV64.OutputBacking p ⟨out, 8⟩ phys) :
      t.mem[phys.toNat]? = (saveLinkState p base sp ra s).mem[phys.toNat]? := by
    rw [result.2]
    exact expectedMemory_outside p out _ e.result.span e.result.contiguous _ phys apart
  have saved := readbackKept e.save e.separateStack outside
  obtain ⟨one, two, three, final, returned, link, spKeep⟩ :=
    stackSuffix (regions := protectedRegions job sp out inputs) e.boundary frame e.valid e.image e.even pc pointer e.returnEven
      (by simp [protectedRegions, writeRegions]) e.save.span ⟨e.stackRead, e.stackUnmasked, e.stackProfile, e.save.aligned⟩ saved
  let a := restoreLinkState base ra t
  let b := stackStep base 22 a sp
  let u := redirect base 23 ra b
  have sameRegister (r : Register) (isPC : r ≠ .PC) (isNext : r ≠ .nextPC)
      (isLink : r ≠ .x1) (isStack : r ≠ .x2) :
      u.regs.get? r = t.regs.get? r :=
    (read_put_other _ .PC r _ isPC).trans ((read_put_other _ .nextPC r _ isNext).trans
      ((read_put_other _ .nextPC r _ isNext).trans ((read_put_other _ .PC r _ isPC).trans
      ((read_put_other _ .x2 r _ isStack).trans ((read_put_other _ .nextPC r _ isNext).trans
      ((read_put_other _ .PC r _ isPC).trans ((read_put_other _ .x1 r _ isLink).trans
      (read_put_other _ .nextPC r _ isNext))))))))
  exact ⟨_, u, .next (e.outside 21) one (.next (e.outside 22) two
    (.next (e.outside 23) three (.done returned))), ⟨returned, link, spKeep, final.stable⟩,
    final, (sameRegister .x10 (by decide) (by decide) (by decide) (by decide)).trans result.1, result.2⟩


theorem viewMem (p : Placement) {s t : Machine} (same : s.mem = t.mem) :
    p.view s = p.view t := by
  unfold Placement.view
  rw [same]

theorem readJobMem (p : Placement) (job : Address) {s t : Machine} (same : s.mem = t.mem) :
    readJob p s job = readJob p t job := by
  unfold readJob ByteEquality.RISCV64.readJob descriptorWord
  rw [viewMem p same]

theorem outcomeMem (p : Placement) (job left right : Address) {s t : Machine} (same : s.mem = t.mem) :
    outcome p s job left right = outcome p t job left right := by
  apply outcome_view (readJobMem p job same)
  · intro i _
    rw [viewMem p same]
  · intro i _
    rw [viewMem p same]

set_option maxHeartbeats 1000000
theorem certifiedInvocation {p : Placement} {base job left right out sp ra : Address}
    {inputs : List Region} {s : Machine} (e : Entry p base job left right out sp ra inputs s) :
    ∃ events u, Certified p base job left right out sp ra inputs events s u ∧ ABI p sp ra s u ∧
      Frame p (writeRegions sp out) s u ∧ Result p base job left right out sp ra s u := by
  obtain ⟨first, second, frame, pc, spSaved, _⟩ :=
    stackPrefix (regions := protectedRegions job sp out inputs) e.boundary e.save
      (by simp [protectedRegions, writeRegions]) e.valid e.image e.even e.pc e.stack e.link
  let scratch := saveLinkState p base sp ra s
  have scratchArg (r : Register) (otherPC : r ≠ .PC) (otherNext : r ≠ .nextPC) (otherSP : r ≠ .x2) :
      scratch.regs.get? r = s.regs.get? r := by
    unfold scratch saveLinkState
    rw [read_put_other _ .PC r _ otherPC, Libp2p.VarintPut.RISCV64.patchWord_regs]
    unfold staged stackStep
    rw [read_put_other _ .nextPC r _ otherNext, read_put_other _ .PC r _ otherPC,
      read_put_other _ .x2 r _ otherSP]
    exact read_put_other _ .nextPC r _ otherNext
  have jobScratch : GPR.descriptor.get scratch = some job :=
    (scratchArg .x10 (by decide) (by decide) (by decide)).trans e.jobArgument
  have leftScratch : GPR.source.get scratch = some left :=
    (scratchArg .x11 (by decide) (by decide) (by decide)).trans e.leftArgument
  have rightScratch : GPR.dest.get scratch = some right :=
    (scratchArg .x12 (by decide) (by decide) (by decide)).trans e.rightArgument
  have outScratch : scratch.regs.get? .x13 = some out :=
    (scratchArg .x13 (by decide) (by decide) (by decide)).trans e.outArgument
  let n := descriptorWord p scratch job 32
  let m := descriptorWord p scratch job 40
  let a := linearState base 2 scratch .count n
  let b := linearState base 3 a .destOffset m
  obtain ⟨third, fourth, fifth, frameC, pcC, memC, stackC, argC, leftC, rightC, nC, mC⟩ :=
    dispatch (regions := protectedRegions job sp out inputs) e.boundary frame e.descriptor
      (by simp [protectedRegions]) e.valid e.image e.even pc jobScratch
  let c := if n = m then redirect base 4 (sitePC base 20) b
    else put (staged base 4 b) .PC (sequentialTarget base 4)
  have head : LocalPath p base (protectedRegions job sp out inputs) [0, 1, 2, 3, 4]
      [observation base 0 s, observation base 1 (stackStep base 0 s (sp + (-16))),
        observation base 2 scratch, observation base 3 a, observation base 4 b] s c :=
    .step first (.step second (.step third (.step fourth (.step fifth (.done c)))))
  have outC : c.regs.get? .x13 = some out :=
    (frameC.stable.registers .x13 rfl).trans e.outArgument
  have descC : readJob p c job = readJob p scratch job := readJobMem p job memC
  have refC : outcome p c job left right = outcome p s job left right :=
    (outcomeMem p job left right memC).trans e.savedOutcome
  by_cases same : n = m
  · have callPC : c.regs.get? .PC = some (sitePC base 20) := by
      change c.regs.get? .PC = some (if n = m then sitePC base 20 else sitePC base 5) at pcC
      rwa [if_pos same] at pcC
    have readLeaf : ByteEquality.RISCV64.readJob p c job = ByteEquality.RISCV64.readJob p s job :=
      congrArg Descriptor.leaf (descC.trans e.savedDescriptor)
    obtain ⟨v, call, leafRun, leafResult, frameV, pcV, spV, _, _, closed⟩ := matchedCall
      (regions := protectedRegions job sp out inputs)
      e.boundary frameC e.leaf e.valid e.image e.even callPC
      (argC.trans jobScratch) (leftC.trans leftScratch) (rightC.trans rightScratch) outC
      (stackC.trans spSaved) e.result.allowed readLeaf
    let linked := callState base c
    have leafMem : linked.mem = scratch.mem := memC
    have matchLinked : (readJob p linked job).leaf.count = (readJob p linked job).rightLength := by
      rw [readJobMem p job leafMem]
      exact same
    have refLinked : ByteEquality.RISCV64.outcome p linked job left right = outcome p s job left right :=
      (outcome_matching matchLinked).symm.trans ((outcomeMem p job left right leafMem).trans e.savedOutcome)
    have output : Result p base job left right out sp ra s v := by
      refine ⟨leafResult.1.trans (congrArg (some ∘ expectedStatus) refLinked), ?_⟩
      have mem := leafResult.2
      change v.mem = expectedMemory p out linked (ByteEquality.RISCV64.outcome p linked job left right) at mem
      exact mem.trans ((expectedMemory_congr p out leafMem _).trans
        (congrArg (expectedMemory p out scratch) refLinked))
    obtain ⟨_, u, runTail, abi, final, result⟩ := finish e frameV pcV spV output
    have runCall := Certified.called (sp := sp) (e.outside 20) e.outsideLeaf call leafRun closed runTail
    exact ⟨_, u, head.prependCertified e.outside runCall, abi, final, result⟩
  · have guardPC : c.regs.get? .PC = some (sitePC base 5) := by
      change c.regs.get? .PC = some (if n = m then sitePC base 20 else sitePC base 5) at pcC
      rwa [if_neg same] at pcC
    have nArg : GPR.count.get c = some (readJob p c job).leaf.count := by
      rw [descC]
      exact nC
    have mArg : GPR.destOffset.get c = some (readJob p c job).rightLength := by
      rw [descC]
      exact mC
    obtain ⟨_, v, middle, frameV, pcV, stackV, statusV, memV⟩ :=
      unequalPath (regions := protectedRegions job sp out inputs) e.boundary frameC e.descriptor
        (by simp [protectedRegions]) e.result (by simp [protectedRegions, writeRegions]) e.valid e.image e.even guardPC
        (argC.trans jobScratch) outC nArg mArg
    have different : (readJob p c job).leaf.count ≠ (readJob p c job).rightLength := by
      rw [descC]
      exact same
    have equalResult : outcome p s job left right =
        (if (readJob p c job).toJob.Valid then some false else none) :=
      refC.symm.trans (outcome_mismatch different)
    have resultV : Result p base job left right out sp ra s v := by
      unfold Result
      rw [equalResult]
      by_cases valid : (readJob p c job).toJob.Valid
      · rw [if_pos valid] at statusV memV ⊢
        exact ⟨statusV, memV.trans (Libp2p.VarintPut.RISCV64.patchWord_mem_congr _ _ _ _ memC)⟩
      · rw [if_neg valid] at statusV memV ⊢
        exact ⟨statusV, memV.trans memC⟩
    obtain ⟨_, u, runTail, abi, final, result⟩ :=
      finish e frameV pcV (stackV.trans (stackC.trans spSaved)) resultV
    exact ⟨_, u, (head.append middle).prependCertified e.outside runTail, abi, final, result⟩

theorem invoke {p : Placement} {base job left right out sp ra : Address}
    {inputs : List Region} {s : Machine} (e : Entry p base job left right out sp ra inputs s) :
    ∃ events u, Observed p base job left right out ra events s u ∧ ABI p sp ra s u ∧
      Frame p (writeRegions sp out) s u ∧ Result p base job left right out sp ra s u := by
  obtain ⟨events, u, run, abi, frame, result⟩ := certifiedInvocation e
  exact ⟨events, u, run.observed, abi, frame, result⟩

#print axioms certifiedInvocation
#print axioms invoke

end Libp2p.ByteComparison.RISCV64

