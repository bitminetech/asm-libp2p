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

def publicTrace (base job left right out sp : Address) (d : Descriptor) : List Event :=
  let wrap := publicEvent base job sp out
  [0, 1, 2, 3, 4].map wrap ++
    ((if d.leaf.count = d.rightLength then
      wrap 20 :: ByteEquality.RISCV64.callEvents (callee base) job left right out d.leaf
    else (unequalSites d).map wrap) ++ [21, 22, 23].map wrap)

def CodeWithin (base pc : Address) : Prop :=
  Span ⟨base, executableExtent⟩ pc 4 ∨
    Span ⟨callee base, ByteEquality.RISCV64.executableExtent⟩ pc 4

def ObservationsWithin (base job sp out : Address) (inputs : List Region) (events : List Event) : Prop :=
  ∀ event ∈ events, CodeWithin base event.1 ∧
    ∀ a ∈ event.2, Within (⟨job, 48⟩ :: stackRegion sp :: inputs) (writeRegions sp out) a

theorem ObservationsWithin.append {base job sp out : Address} {inputs : List Region} {xs ys : List Event}
    (one : ObservationsWithin base job sp out inputs xs) (two : ObservationsWithin base job sp out inputs ys) :
    ObservationsWithin base job sp out inputs (xs ++ ys) := by
  intro event known
  rcases List.mem_append.mp known with h | h
  · exact one _ h
  · exact two _ h

theorem Entry.wrapperBounds {p : Placement} {base job left right out sp ra : Address}
    {inputs : List Region} {s : Machine} (e : Entry p base job left right out sp ra inputs s)
    (sites : List Index) : ObservationsWithin base job sp out inputs (sites.map (publicEvent base job sp out)) := by
  intro event membership
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp membership
  exact ⟨Or.inl (publicEvent_instruction e.valid),
    wrapperAccessWithin e.descriptor e.save e.result.span e.result.allowed i⟩

theorem closedLeafEventBounds {p base target inputs output is events s t}
    (run : ByteEquality.RISCV64.ClosedRun p base target inputs output is events s t)
    (valid : (⟨base, ByteEquality.RISCV64.executableExtent⟩ : Region).Valid) :
    ∀ event ∈ events, Span ⟨base, ByteEquality.RISCV64.executableExtent⟩ event.1 4 := by
  induction run with
  | stop => simp
  | @step i indices event events s m t head _ ih =>
    intro selected h
    rcases List.mem_cons.mp h with rfl | later
    · obtain ⟨_, observed⟩ := head.2 [] (by simp [ByteEquality.RISCV64.SafeBatch])
      rw [← observed]
      exact ByteEquality.RISCV64.codeWithin valid i
    · exact ih _ later

theorem nativeBounds {p base job left right out sp inputs s t}
    (e : ByteEquality.RISCV64.Entry p (callee base) job left right out (sequentialTarget base 20) inputs s)
    (run : ByteEquality.RISCV64.ClosedRun p (callee base) (sequentialTarget base 20) inputs ⟨out, 8⟩
      (ByteEquality.RISCV64.callSites (ByteEquality.RISCV64.readJob p s job))
      (ByteEquality.RISCV64.callEvents (callee base) job left right out (ByteEquality.RISCV64.readJob p s job)) s t) :
    ObservationsWithin base job sp out inputs
      (ByteEquality.RISCV64.callEvents (callee base) job left right out (ByteEquality.RISCV64.readJob p s job)) := by
  intro event included
  refine ⟨Or.inr (closedLeafEventBounds run e.code.valid event included), ?_⟩
  intro a accessed
  have loan := ByteEquality.RISCV64.dataWithin e a (List.mem_flatMap.mpr ⟨event, included, accessed⟩)
  unfold Libp2p.Copy.RISCV64.AccessWithin at loan
  unfold Within
  cases isWrite : a.write
  · simp only [isWrite, Bool.false_eq_true, if_false] at loan
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨r, registered, span⟩ := loan
    exact ⟨r, by simp [registered], span⟩
  · simp only [isWrite, if_true] at loan
    simp only [if_true]
    exact ⟨⟨out, 8⟩, by simp [writeRegions], loan⟩

def MatchedCleared (p : Placement) (job left right : Address) (s u : Machine) : Prop :=
  (readJob p s job).leaf.count = (readJob p s job).rightLength →
    (outcome p s job left right).isSome = true → ByteEquality.RISCV64.Cleared u

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000
theorem finish {p : Placement} {base job left right out sp ra : Address}
    {inputs : List Region} {s t : Machine} (e : Entry p base job left right out sp ra inputs s)
    (frame : Frame p (writeRegions sp out) s t) (pc : t.regs.get? .PC = some (sitePC base 21))
    (pointer : t.regs.get? .x2 = some (sp + (-16))) (result : Result p base job left right out sp ra s t) :
    ∃ u, Certified p base job left right out sp ra inputs
      ([21, 22, 23].map (publicEvent base job sp out)) t u ∧ ABI p sp ra s u ∧
      Frame p (writeRegions sp out) s u ∧ Result p base job left right out sp ra s u ∧
      (ByteEquality.RISCV64.Cleared t → ByteEquality.RISCV64.Cleared u) := by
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
  have readEvent : observation base 21 t = publicEvent base job sp out 21 :=
    (stackAccess_data pointer).2
  have popEvent : observation base 22 a = publicEvent base job sp out 22 := cleanAccess (by decide)
  have exitEvent : observation base 23 b = publicEvent base job sp out 23 := cleanAccess (by decide)
  have suffixPath : Certified p base job left right out sp ra inputs
      ([21, 22, 23].map (publicEvent base job sp out)) t u := by
    simp only [List.map_cons, List.map_nil, ← readEvent, ← popEvent, ← exitEvent]
    exact .next (e.outside 21) one (.next (e.outside 22) two
      (.next (e.outside 23) three (.done returned)))
  refine ⟨u, suffixPath, ⟨returned, link, spKeep, final.stable⟩, final,
    ⟨(sameRegister .x10 (by decide) (by decide) (by decide) (by decide)).trans result.1, result.2⟩, ?_⟩
  intro cleared
  exact ⟨(sameRegister .x5 (by decide) (by decide) (by decide) (by decide)).trans cleared.1,
    (sameRegister .x6 (by decide) (by decide) (by decide) (by decide)).trans cleared.2.1,
    (sameRegister .x28 (by decide) (by decide) (by decide) (by decide)).trans cleared.2.2⟩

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
    ∃ u, Certified p base job left right out sp ra inputs
      (publicTrace base job left right out sp (readJob p s job)) s u ∧ ABI p sp ra s u ∧
      Frame p (writeRegions sp out) s u ∧ Result p base job left right out sp ra s u ∧
      MatchedCleared p job left right s u ∧ ObservationsWithin base job sp out inputs
        (publicTrace base job left right out sp (readJob p s job)) := by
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
  let early := stackStep base 0 s (sp + (-16))
  have aArg : GPR.descriptor.get a = some job :=
    (linearOther (by decide) base 2 scratch n :
      GPR.descriptor.get a = GPR.descriptor.get scratch).trans jobScratch
  have evt0 : observation base 0 s = publicEvent base job sp out 0 := cleanAccess (by decide)
  have evt1 : observation base 1 early = publicEvent base job sp out 1 :=
    (stackAccess_data (stackStep_stack base 0 s _)).1
  have evt2 : observation base 2 scratch = publicEvent base job sp out 2 := jobAccess_data .leftCount jobScratch
  have evt3 : observation base 3 a = publicEvent base job sp out 3 := jobAccess_data .rightCount aArg
  have evt4 : observation base 4 b = publicEvent base job sp out 4 := cleanAccess (by decide)
  have head : LocalPath p base (protectedRegions job sp out inputs) [0, 1, 2, 3, 4]
      ([0, 1, 2, 3, 4].map (publicEvent base job sp out)) s c := by
    simp only [List.map_cons, List.map_nil, ← evt0, ← evt1, ← evt2, ← evt3, ← evt4]
    exact .step first (.step second (.step third (.step fourth (.step fifth (.done c)))))
  have outC : c.regs.get? .x13 = some out :=
    (frameC.stable.registers .x13 rfl).trans e.outArgument
  have descC : readJob p c job = readJob p scratch job := readJobMem p job memC
  have refC : outcome p c job left right = outcome p s job left right :=
    (outcomeMem p job left right memC).trans e.savedOutcome
  have savedLengths : (readJob p s job).leaf.count = n ∧ (readJob p s job).rightLength = m :=
    ⟨congrArg (fun d => d.leaf.count) e.savedDescriptor.symm,
      congrArg Descriptor.rightLength e.savedDescriptor.symm⟩
  by_cases same : n = m
  · have callPC : c.regs.get? .PC = some (sitePC base 20) := by
      change c.regs.get? .PC = some (if n = m then sitePC base 20 else sitePC base 5) at pcC
      rwa [if_pos same] at pcC
    have readLeaf : ByteEquality.RISCV64.readJob p c job = ByteEquality.RISCV64.readJob p s job :=
      congrArg Descriptor.leaf (descC.trans e.savedDescriptor)
    obtain ⟨v, call, leafRun, leafResult, frameV, pcV, spV, _, clearLeaf, closed, leafEntry⟩ := matchedCall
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
    obtain ⟨u, runTail, abi, final, result, preservesClear⟩ := finish e frameV pcV spV output
    have runCall := Certified.called (sp := sp) (e.outside 20) e.outsideLeaf call leafRun closed runTail
    have complete := head.prependCertified e.outside runCall
    have eventCall : observation base 20 c = publicEvent base job sp out 20 := cleanAccess (by decide)
    have leafJob : ByteEquality.RISCV64.readJob p linked job = (readJob p s job).leaf :=
      congrArg Descriptor.leaf ((readJobMem p job leafMem).trans e.savedDescriptor)
    change Certified p base job left right out sp ra inputs
      ([0, 1, 2, 3, 4].map (publicEvent base job sp out) ++
        (observation base 20 c ::
          (ByteEquality.RISCV64.callEvents (callee base) job left right out
            (ByteEquality.RISCV64.readJob p linked job) ++ [21, 22, 23].map (publicEvent base job sp out)))) s u at complete
    rw [eventCall, leafJob] at complete
    have declass : MatchedCleared p job left right s u := by
      intro _ present
      apply preservesClear
      apply clearLeaf
      rwa [refLinked]
    have guarded : (readJob p s job).leaf.count = (readJob p s job).rightLength :=
      savedLengths.1.trans (same.trans savedLengths.2.symm)
    refine ⟨u, ?_, abi, final, result, declass, ?_⟩
    · simpa only [publicTrace, if_pos (savedLengths.1.trans (same.trans savedLengths.2.symm)),
      List.cons_append] using complete
    · have native := nativeBounds (sp := sp) leafEntry closed
      rw [leafJob] at native
      have joined := (e.wrapperBounds [0, 1, 2, 3, 4]).append
        (((e.wrapperBounds [20]).append native).append (e.wrapperBounds [21, 22, 23]))
      simpa only [publicTrace, if_pos guarded, List.map_cons, List.map_nil,
        List.cons_append, List.nil_append] using joined
  · have guardPC : c.regs.get? .PC = some (sitePC base 5) := by
      change c.regs.get? .PC = some (if n = m then sitePC base 20 else sitePC base 5) at pcC
      rwa [if_neg same] at pcC
    have nArg : GPR.count.get c = some (readJob p c job).leaf.count := by
      rw [descC]
      exact nC
    have mArg : GPR.destOffset.get c = some (readJob p c job).rightLength := by
      rw [descC]
      exact mC
    obtain ⟨v, middle, frameV, pcV, stackV, statusV, memV⟩ :=
      unequalPath (sp := sp) (regions := protectedRegions job sp out inputs) e.boundary frameC e.descriptor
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
    obtain ⟨u, runTail, abi, final, result, _⟩ :=
      finish e frameV pcV (stackV.trans (stackC.trans spSaved)) resultV
    have complete := (head.append middle).prependCertified e.outside runTail
    have earlier : readJob p c job = readJob p s job := descC.trans e.savedDescriptor
    rw [earlier] at complete
    simp only [List.append_assoc] at complete
    have diff : (readJob p s job).leaf.count ≠ (readJob p s job).rightLength :=
      fun eq => same (savedLengths.1.symm.trans (eq.trans savedLengths.2))
    refine ⟨u, ?_, abi, final, result, fun agree => False.elim (diff agree), ?_⟩
    · simpa only [publicTrace, if_neg diff] using complete
    · simpa only [publicTrace, if_neg diff] using
        (e.wrapperBounds [0, 1, 2, 3, 4]).append
          ((e.wrapperBounds (unequalSites (readJob p s job))).append (e.wrapperBounds [21, 22, 23]))

theorem invoke {p : Placement} {base job left right out sp ra : Address}
    {inputs : List Region} {s : Machine} (e : Entry p base job left right out sp ra inputs s) :
    ∃ events u, Observed p base job left right out ra events s u ∧ ABI p sp ra s u ∧
      Frame p (writeRegions sp out) s u ∧ Result p base job left right out sp ra s u := by
  obtain ⟨u, run, abi, frame, result, _, _⟩ := certifiedInvocation e
  exact ⟨_, u, run.observed, abi, frame, result⟩

#print axioms certifiedInvocation
#print axioms invoke

end Libp2p.ByteComparison.RISCV64

