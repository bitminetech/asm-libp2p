import Proofs.CopyRISCV64Pointers
import Proofs.CopyLayout

namespace Libp2p.Copy.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM

def readCopyJob (p : Placement) (s : Machine) (job : Address) : WordJob :=
  ⟨descriptorWord p s job 0, descriptorWord p s job 8, descriptorWord p s job 16,
    descriptorWord p s job 24, descriptorWord p s job 32, descriptorWord p s job 40⟩

theorem descriptorWord_mem {p : Placement} {s t : Machine} (same : s.mem = t.mem)
    (job : Address) (i : BitVec 12) : descriptorWord p s job i = descriptorWord p t job i := by
  unfold descriptorWord Placement.view
  rw [same]

theorem roomReject (extent offset count : Word) :
    machineRoom offset count extent = false ↔
      extent.toNat < offset.toNat ∨ (extent - offset).toNat < count.toNat := by
  simp only [machineRoom, Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]

theorem unsafeOverlap (source destination count : Word) :
    machineForwardSafe source destination count = false ↔
      source.toNat < destination.toNat ∧ (destination - source).toNat < count.toNat := by
  simp only [machineForwardSafe, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_le]

def validationTrace (job : WordJob) : List Index :=
  let destination := [0, 1, 2] ++ destinationCheckTrace job.stateExtent job.destinationOffset
  if !machineRoom job.destinationOffset job.count job.stateExtent then destination
  else
    let mode := destination ++ [6, 7, 8, 9]
    if job.mode = 0 then mode ++ sourceCheckTrace job.sourceExtent job.sourceOffset ++
      (if machineRoom job.sourceOffset job.count job.sourceExtent then [21, 22] else [])
    else if job.mode ≠ 1 then mode ++ [10, 11]
    else if job.sourceExtent ≠ 0 then mode ++ [10, 11, 12]
    else
      let overlap := mode ++ [10, 11, 12] ++ overlapTrace job.sourceOffset job.destinationOffset
      if !machineForwardSafe job.sourceOffset job.destinationOffset job.count then overlap
      else overlap ++ [16, 17] ++ sourceCheckTrace job.stateExtent job.sourceOffset ++
        (if machineRoom job.sourceOffset job.count job.stateExtent then [21, 22] else [])

def validationAccess (job : WordJob) (arg : Address) : List DataAccess :=
  (([40, 32, 16] : List (BitVec 12)) ++
    if !machineRoom job.destinationOffset job.count job.stateExtent then []
    else [24, 8, 0] ++
      if job.mode = 0 then []
      else if job.mode ≠ 1 then []
      else if job.sourceExtent ≠ 0 then []
      else if !machineForwardSafe job.sourceOffset job.destinationOffset job.count then []
      else [16]).map (descriptorAccess arg)

private theorem destinationFree (extent offset : Word) :
    ∀ i ∈ destinationCheckTrace extent offset, AccessFree i := by
  unfold destinationCheckTrace
  split <;> intro i member
  · simp only [List.mem_singleton] at member
    subst i
    trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> trivial

private theorem sourceFree (extent offset : Word) :
    ∀ i ∈ sourceCheckTrace extent offset, AccessFree i := by
  unfold sourceCheckTrace
  split <;> intro i member
  · simp only [List.mem_singleton] at member
    subst i
    trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> trivial

private theorem overlapFree (src dst : Word) :
    ∀ i ∈ overlapTrace src dst, AccessFree i := by
  unfold overlapTrace
  split <;> intro i member
  · simp only [List.mem_singleton] at member
    subst i
    trivial
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> trivial

private theorem finishPointersFree : ∀ i ∈ ([21, 22] : List Index), AccessFree i := by
  intro i member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> trivial

def planReady (base : Address) (plan : Nat × Option (Word × Word × Word)) (t : Machine) : Prop :=
  match plan.2 with
  | some (src, dst, count) => t.regs.get? .PC = some (sitePC base 23) ∧
    GPR.source.get t = some src ∧ GPR.dest.get t = some dst ∧ GPR.count.get t = some count
  | none => t.regs.get? .PC = some (sitePC base (if plan.1 = 1 then 43 else 45))

theorem validateSource {p : Placement} {base : Address} {s t : Machine}
    {inputs : List Region} {output : Region} {src dst srcOffset dstOffset count extent : Word}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 18))
    (source : GPR.source.get t = some src) (destination : GPR.dest.get t = some dst)
    (sourceOffset : GPR.sourceOffset.get t = some srcOffset)
    (destinationOffset : GPR.destOffset.get t = some dstOffset)
    (extentReg : GPR.scratch.get t = some extent) (countReg : GPR.count.get t = some count) :
    ∃ u, LocalAccess p base inputs output (sourceCheckTrace extent srcOffset ++
      if machineRoom srcOffset count extent then [21, 22] else []) [] t u ∧ Frame p output s u ∧
      u.mem = t.mem ∧ planReady base
        (if machineRoom srcOffset count extent then (0, some (src + srcOffset, dst + dstOffset, count))
          else (1, none)) u := by
  obtain ⟨checked, checks, stable, next, mem, kept⟩ :=
    sourceCheck boundary code frame pc extentReg sourceOffset countReg
  have log := checks.accessFree (sourceFree extent srcOffset)
  cases room : machineRoom srcOffset count extent
  · have rejected := (roomReject extent srcOffset count).mp room
    rw [if_pos rejected] at next
    simp only [Bool.false_eq_true, if_false, List.append_nil, planReady]
    exact ⟨checked, log, stable, mem, next⟩
  · have accepted : ¬(extent.toNat < srcOffset.toNat ∨ (extent - srcOffset).toNat < count.toNat) :=
      fun h => Bool.noConfusion (room.symm.trans ((roomReject extent srcOffset count).mpr h))
    rw [if_neg accepted] at next
    obtain ⟨u, formed, stableU, pcU, memU, srcU, dstU, keepU⟩ := formPointers boundary code stable next
      ((kept .source (by decide)).trans source) ((kept .dest (by decide)).trans destination)
      ((kept .sourceOffset (by decide)).trans sourceOffset) ((kept .destOffset (by decide)).trans destinationOffset)
    simp only [if_true, planReady]
    exact ⟨u, log.append (formed.accessFree finishPointersFree), stableU, memU.trans mem, pcU, srcU, dstU,
      (keepU .count (by decide) (by decide)).trans ((kept .count (by decide)).trans countReg)⟩

def sourcePlan (src dst srcOffset dstOffset count extent : Word) :=
  if machineRoom srcOffset count extent then (0, some (src + srcOffset, dst + dstOffset, count))
  else (1, none)

def sourceTrace (extent srcOffset count : Word) : List Index :=
  sourceCheckTrace extent srcOffset ++ if machineRoom srcOffset count extent then [21, 22] else []

def sharedPlan (job : WordJob) (dst : Word) : Nat × Option (Word × Word × Word) :=
  if !machineForwardSafe job.sourceOffset job.destinationOffset job.count then (2, none)
  else sourcePlan dst dst job.sourceOffset job.destinationOffset job.count job.stateExtent

def sharedTrace (job : WordJob) : List Index :=
  let overlap := overlapTrace job.sourceOffset job.destinationOffset
  if !machineForwardSafe job.sourceOffset job.destinationOffset job.count then overlap
  else overlap ++ [16, 17] ++ sourceTrace job.stateExtent job.sourceOffset job.count

theorem validateShared {p : Placement} {base arg dst : Address} {s t : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (frame : Frame p output s t) (pc : t.regs.get? .PC = some (sitePC base 13))
    (reads : DescriptorReads inputs arg) (same : t.mem = s.mem)
    (argument : GPR.descriptor.get t = some arg) (destination : GPR.dest.get t = some dst)
    (src : GPR.sourceOffset.get t = some (readCopyJob p s arg).sourceOffset)
    (offset : GPR.destOffset.get t = some (readCopyJob p s arg).destinationOffset)
    (count : GPR.count.get t = some (readCopyJob p s arg).count) :
    ∃ u, LocalAccess p base inputs output (sharedTrace (readCopyJob p s arg))
      (if !machineForwardSafe (readCopyJob p s arg).sourceOffset (readCopyJob p s arg).destinationOffset
        (readCopyJob p s arg).count then [] else [descriptorAccess arg 16]) t u ∧ Frame p output s u ∧
      u.mem = t.mem ∧ planReady base (sharedPlan (readCopyJob p s arg) dst) u := by
  let job := readCopyJob p s arg
  obtain ⟨checked, check, stable, next, mem, kept⟩ :=
    overlapCheck boundary code frame pc src offset count
  have log := check.accessFree (overlapFree job.sourceOffset job.destinationOffset)
  cases safe : machineForwardSafe job.sourceOffset job.destinationOffset job.count
  · have reject := (unsafeOverlap job.sourceOffset job.destinationOffset job.count).mp safe
    rw [if_pos reject] at next
    refine ⟨checked, ?_, stable, mem, ?_⟩
    · simpa [sharedTrace, ← show job = readCopyJob p s arg from rfl, safe] using log
    · simp only [sharedPlan, ← show job = readCopyJob p s arg from rfl, safe, Bool.not_false, if_true,
        planReady]
      exact next
  · have accept : ¬(job.sourceOffset.toNat < job.destinationOffset.toNat ∧
        (job.destinationOffset - job.sourceOffset).toNat < job.count.toNat) :=
      fun h => Bool.noConfusion (safe.symm.trans ((unsafeOverlap _ _ _).mpr h))
    rw [if_neg accept] at next
    obtain ⟨loaded, load, stableL, pcL, memL, sourceL, extentL, keptL⟩ :=
      withinSource boundary code stable next ((kept .descriptor (by decide)).trans argument)
        ((kept .dest (by decide)).trans destination) reads
    have extent : GPR.scratch.get loaded = some job.stateExtent := by
      rw [extentL, descriptorWord_mem (mem.trans same)]
      rfl
    obtain ⟨u, run, stableU, memU, ready⟩ := validateSource boundary code stableL pcL sourceL
      ((keptL .dest (by decide) (by decide)).trans ((kept .dest (by decide)).trans destination))
      ((keptL .sourceOffset (by decide) (by decide)).trans ((kept .sourceOffset (by decide)).trans src))
      ((keptL .destOffset (by decide) (by decide)).trans ((kept .destOffset (by decide)).trans offset))
      extent ((keptL .count (by decide) (by decide)).trans ((kept .count (by decide)).trans count))
    refine ⟨u, ?_, stableU, memU.trans (memL.trans mem), ?_⟩
    · simpa only [sharedTrace, ← show job = readCopyJob p s arg from rfl, safe, Bool.not_true, Bool.false_eq_true,
        if_false, sourceTrace] using (log.append load).append run
    · simpa only [sharedPlan, ← show job = readCopyJob p s arg from rfl, safe, Bool.not_true, Bool.false_eq_true,
        if_false, sourcePlan] using ready

set_option maxHeartbeats 800000 in
theorem validate {p : Placement} {base arg src dst : Address} {s : Machine}
    {inputs : List Region} {output : Region}
    (boundary : Boundary p s base inputs output) (code : InvocationCode p base s)
    (pc : s.regs.get? .PC = some (sitePC base 0)) (reads : DescriptorReads inputs arg)
    (argument : GPR.descriptor.get s = some arg)
    (source : GPR.source.get s = some src) (destination : GPR.dest.get s = some dst) :
    ∃ t, LocalAccess p base inputs output (validationTrace (readCopyJob p s arg)) (validationAccess (readCopyJob p s arg) arg) s t ∧ Frame p output s t ∧
      t.mem = s.mem ∧ planReady base (wordPlan (readCopyJob p s arg) src dst) t := by
  let j := readCopyJob p s arg
  change ∃ t, LocalAccess p base inputs output (validationTrace j) (validationAccess j arg) s t ∧ Frame p output s t ∧
    t.mem = s.mem ∧ planReady base (wordPlan j src dst) t
  obtain ⟨a, pre, fa, pca, ma, countA, dstOffA, extentA, keptA⟩ :=
    destinationPrefix boundary code pc argument reads
  obtain ⟨b, bounds, fb, pcb, mb, keptB⟩ := destinationCheck boundary code fa pca extentA dstOffA countA
  change b.regs.get? .PC = some (sitePC base (if j.stateExtent.toNat < j.destinationOffset.toNat ∨
    (j.stateExtent - j.destinationOffset).toNat < j.count.toNat then 43 else 6)) at pcb
  have destLog := bounds.accessFree (destinationFree j.stateExtent j.destinationOffset)
  have endDest : b.mem = s.mem := mb.trans ma
  by_cases reject : j.stateExtent.toNat < j.destinationOffset.toNat ∨
    (j.stateExtent - j.destinationOffset).toNat < j.count.toNat
  · have noRoom := (roomReject _ _ _).mpr reject
    rw [if_pos reject] at pcb
    refine ⟨b, ?_, fb, endDest, ?_⟩
    · simpa only [validationTrace, validationAccess, noRoom, Bool.not_false, if_true, List.append_nil] using pre.append destLog
    · simpa only [wordPlan, noRoom, Bool.not_false, if_true, planReady] using pcb
  have yesRoom : machineRoom j.destinationOffset j.count j.stateExtent = true := by
    cases h : machineRoom j.destinationOffset j.count j.stateExtent
    · exact False.elim (reject ((roomReject _ _ _).mp h))
    · rfl
  rw [if_neg reject] at pcb
  have argB := (keptB .descriptor (by decide)).trans
    ((keptA .descriptor (by decide) (by decide) (by decide)).trans argument)
  obtain ⟨c, desc, fc, pcc, mc, srcOffC, srcExtentC, modeC, keptC⟩ :=
    modePrefix boundary code fb pcb argB reads
  obtain ⟨d, mode, fd, pcd, md, keptD⟩ := selectMode boundary code fc pcc modeC
  have modeLog := LocalAccess.single mode (freeAccess_eq (show AccessFree 9 from trivial) c)
  have pathToMode := (pre.append destLog).append (desc.append modeLog)
  have endMode : d.mem = s.mem := md.trans (mc.trans endDest)
  have srcOffD : GPR.sourceOffset.get d = some j.sourceOffset := by
    rw [keptD, srcOffC, descriptorWord_mem endDest]
    rfl
  have extentD : GPR.scratch.get d = some j.sourceExtent := by
    rw [keptD, srcExtentC, descriptorWord_mem endDest]
    rfl
  have modeD : GPR.mode.get d = some j.mode := by
    rw [keptD, modeC, descriptorWord_mem endDest]
    rfl
  have keepD (r : GPR) (srcOff : r ≠ .sourceOffset) (scratch : r ≠ .scratch) (mode : r ≠ .mode) :
      r.get d = r.get a :=
    (keptD r).trans ((keptC r srcOff scratch mode).trans (keptB r scratch))
  have srcD := (keepD .source (by decide) (by decide) (by decide)).trans
    ((keptA .source (by decide) (by decide) (by decide)).trans source)
  have dstD := (keepD .dest (by decide) (by decide) (by decide)).trans
    ((keptA .dest (by decide) (by decide) (by decide)).trans destination)
  have offD := (keepD .destOffset (by decide) (by decide) (by decide)).trans dstOffA
  have countD := (keepD .count (by decide) (by decide) (by decide)).trans countA
  have argD := (keptD .descriptor).trans ((keptC .descriptor (by decide) (by decide) (by decide)).trans argB)
  rw [descriptorWord_mem endDest] at pcd
  change d.regs.get? .PC = some (sitePC base (if j.mode = 0 then 18 else 10)) at pcd
  by_cases disjoint : j.mode = 0
  · rw [if_pos disjoint] at pcd
    obtain ⟨u, run, stable, mem, ready⟩ := validateSource boundary code fd pcd srcD dstD
      srcOffD offD extentD countD
    refine ⟨u, ?_, stable, mem.trans endMode, ?_⟩
    · simpa only [validationTrace, validationAccess, yesRoom, Bool.not_true, Bool.false_eq_true, if_false, disjoint, if_true,
        List.append_assoc, List.append_nil, List.map_append] using pathToMode.append run
    · simpa only [wordPlan, yesRoom, Bool.not_true, Bool.false_eq_true, if_false, disjoint, if_true] using ready
  rw [if_neg disjoint] at pcd
  obtain ⟨e, checkMode, fe, pce, me, keptE⟩ := modeOneCheck boundary code fd pcd modeD
  have modeOneLog := checkMode.accessFree (by
    intro i hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with rfl | rfl <;> trivial)
  by_cases wrong : j.mode ≠ 1
  · rw [if_pos wrong] at pce
    refine ⟨e, ?_, fe, me.trans endMode, ?_⟩
    · simpa only [validationTrace, validationAccess, yesRoom, Bool.not_true, Bool.false_eq_true, if_false, disjoint,
        if_pos wrong, List.append_assoc, List.append_nil, List.map_append] using pathToMode.append modeOneLog
    · have bad : j.mode ≠ 1 ∨ j.sourceExtent ≠ 0 ∨
          (!machineForwardSafe j.sourceOffset j.destinationOffset j.count) = true := Or.inl wrong
      simpa only [wordPlan, yesRoom, Bool.not_true, Bool.false_eq_true, if_false, disjoint,
        if_pos bad, planReady] using pce
  rw [if_neg wrong] at pce
  obtain ⟨f, checkEmpty, ff, pcf, mf, keptF⟩ :=
    emptySourceCheck boundary code fe pce ((keptE .scratch (by decide)).trans extentD)
  have emptyLog := LocalAccess.single checkEmpty (freeAccess_eq (show AccessFree 12 from trivial) e)
  have pathToMode := (pathToMode.append modeOneLog).append emptyLog
  have endChecks : f.mem = s.mem := mf.trans (me.trans endMode)
  by_cases notEmpty : j.sourceExtent ≠ 0
  · rw [if_pos notEmpty] at pcf
    refine ⟨f, ?_, ff, endChecks, ?_⟩
    · simpa only [validationTrace, validationAccess, yesRoom, Bool.not_true, Bool.false_eq_true, if_false, disjoint, wrong,
        if_pos notEmpty, List.append_assoc, List.append_nil, List.map_append] using pathToMode
    · have bad : j.mode ≠ 1 ∨ j.sourceExtent ≠ 0 ∨
          (!machineForwardSafe j.sourceOffset j.destinationOffset j.count) = true := Or.inr (Or.inl notEmpty)
      simpa only [wordPlan, yesRoom, Bool.not_true, Bool.false_eq_true, if_false, disjoint,
        if_pos bad, planReady] using pcf
  rw [if_neg notEmpty] at pcf
  have keepF (q : GPR) (apart : q ≠ .value) : q.get f = q.get d :=
    (keptF q).trans (keptE q apart)
  obtain ⟨u, shared, stable, mem, ready⟩ := validateShared boundary code ff pcf reads endChecks
    ((keepF .descriptor (by decide)).trans argD) ((keepF .dest (by decide)).trans dstD)
    ((keepF .sourceOffset (by decide)).trans srcOffD) ((keepF .destOffset (by decide)).trans offD)
    ((keepF .count (by decide)).trans countD)
  refine ⟨u, ?_, stable, mem.trans endChecks, ?_⟩
  · cases safe : machineForwardSafe j.sourceOffset j.destinationOffset j.count <;>
      simpa only [validationTrace, validationAccess, yesRoom, disjoint, wrong, notEmpty,
        sharedTrace, sourceTrace, safe, List.append_nil, List.map_append,
        Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, if_true, List.append_assoc, ← show j = readCopyJob p s arg from rfl]
        using pathToMode.append shared
  · simpa only [wordPlan, yesRoom, disjoint, wrong, notEmpty, false_or, Bool.not_true, Bool.false_eq_true,
      if_false, sharedPlan, sourcePlan] using ready

end Libp2p.Copy.RISCV64
