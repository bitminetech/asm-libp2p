import Proofs.ByteComparisonX86_64Trace

namespace Libp2p.ByteComparison.X86_64

open X86
open VarintPut.X86_64 (Observation)
open ByteEquality.X86_64 (descriptor)

def entryLog (base : Val) (s : Cpu) : List Observation :=
  fixedLog base s.regs.rdi s.regs.rcx [0, 1, 2, 3, 4, 20] s.regs.rsp

def exitLog (base : Val) (s : Cpu) : List Observation :=
  fixedLog base s.regs.rdi s.regs.rcx [21, 22] (s.regs.rsp - 8#64)

def trace (base : Val) (s : Cpu) : List Observation :=
  if (descriptor s).count = rightLength s then
    entryLog base s ++ ByteEquality.X86_64.trace (leafInput base s) ++ exitLog base s
  else fixedLog base s.regs.rdi s.regs.rcx (mismatchSites s) s.regs.rsp

private theorem mismatchLast (s : Cpu) : LastReturn (mismatchSites s) := by
  by_cases off : GuardSide.left.failedOffset (publicReady s) <;>
    by_cases stop : bad .left (publicReady s) <;>
    by_cases other : GuardSide.right.failedOffset (publicReady s) <;>
    by_cases valid : (job s).Valid <;>
    simp [mismatchSites, guardSites, GuardSide.sites, off, stop, other, valid, LastReturn,
      GuardSide.readSite, GuardSide.subSite, GuardSide.carrySite, GuardSide.cmpSite, GuardSide.lenSite]

private theorem body_preserves {base stop : Val} {u v : Cpu} {sites events}
    (run : ByteEquality.X86_64.Observed base stop sites events u v) : ByteEquality.X86_64.Saves u v := by
  induction run with
  | done => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | next _ live _ _ _ ih =>
    exact ByteEquality.X86_64.Saves.trans (ByteEquality.X86_64.stepSaves _ live _) ih

theorem traced_invocation {base : Val} {s : Cpu} (entry : Entry base s) :
    ∃ t, FirstReturn base (returnAddress s) (trace base s) s t ∧ ABI s t ∧
      t.mem = resultMemory base s (outcome s) (callsLeaf s) ∧ t.regs.rax = statusWord (outcome s) ∧
      ((descriptor s).count = rightLength s → (descriptor s).toJob.Valid → Cleared t) := by
  by_cases matchLen : (descriptor s).count = rightLength s
  · obtain ⟨u, v, t, front, body, back, ret, live, sp, mem, status, geom, vSP, leaf, clear⟩ := matched entry matchLen
    have exits : wrapperLog [21, 22] v = exitLog base s := by
      have a := front.saves
      have saved := a.trans (body_preserves body)
      rw [back.fixed (by simp [LastReturn]) entry.canonicalCallee, exitLog, vSP,
        saved.2.2.2.2.2.2.1, saved.2.2.2.2.2.2.2]
    have begins : wrapperLog [0, 1, 2, 3, 4, 20] s = entryLog base s :=
      front.fixed (by simp [LastReturn]) entry.canonicalCallee
    have bodyLog : ByteEquality.X86_64.trace u = ByteEquality.X86_64.trace (leafInput base s) :=
      ByteEquality.X86_64.equal.publicTrace (callee base) _ _ leaf entry.leaf geom.job
        geom.jobBase geom.leftBase geom.rightBase geom.resultBase geom.stack
    have endRun : FirstReturn base (returnAddress s) (exitLog base s) v t := by
      simpa only [exits, List.append_nil] using back.first entry.outside (.done _ ret)
    have bodyRun := callee_first body entry.outsideCallee endRun
    have run : FirstReturn base (returnAddress s) (trace base s) s t := by
      simpa only [trace, if_pos matchLen, begins, bodyLog, List.append_assoc] using front.first entry.outside bodyRun
    have calls : callsLeaf s = true := decide_eq_true matchLen
    exact ⟨t, run, ⟨ret, live, sp, run.saves, run.ambient⟩, calls ▸ mem, status, fun _ => clear⟩
  · obtain ⟨t, localRun, ret, live, sp, mem, status⟩ := unmatched entry matchLen
    have observed := localRun.fixed (mismatchLast s) entry.canonicalCallee
    have run : FirstReturn base (returnAddress s) (trace base s) s t := by
      simpa only [trace, if_neg matchLen, observed, List.append_nil] using localRun.first entry.outside (.done _ ret)
    have calls : callsLeaf s = false := decide_eq_false matchLen
    exact ⟨t, run, ⟨ret, live, sp, run.saves, run.ambient⟩, calls ▸ mem, status, fun yes => False.elim (matchLen yes)⟩

structure SamePublic (s t : Cpu) : Prop where
  descriptor : descriptor s = descriptor t
  rightLength : rightLength s = rightLength t
  jobBase : s.regs.rdi = t.regs.rdi
  leftBase : s.regs.rsi = t.regs.rsi
  rightBase : s.regs.rdx = t.regs.rdx
  resultBase : s.regs.rcx = t.regs.rcx
  stack : s.regs.rsp = t.regs.rsp

private theorem side_shape (s : Cpu) :
    GuardSide.left.extent (publicReady s) = (descriptor s).leftExtent ∧
    GuardSide.left.offset (publicReady s) = (descriptor s).leftOffset ∧
    (publicReady s).regs.get GuardSide.left.lenReg = (descriptor s).count ∧
    GuardSide.right.extent (publicReady s) = (descriptor s).rightExtent ∧
    GuardSide.right.offset (publicReady s) = (descriptor s).rightOffset ∧
    (publicReady s).regs.get GuardSide.right.lenReg = rightLength s := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  change s.mem.readSize .q (s.regs.rdi + 0#64) = s.mem.readSize .q s.regs.rdi
  rw [BitVec.add_zero]

private theorem mismatch_public {s t : Cpu} (same : SamePublic s t) : mismatchSites s = mismatchSites t := by
  obtain ⟨sl0, sl1, sl2, sr0, sr1, sr2⟩ := side_shape s
  obtain ⟨tl0, tl1, tl2, tr0, tr1, tr2⟩ := side_shape t
  have publicJob : job s = job t := by rw [job, job, same.descriptor, same.rightLength]
  have leftOffset : GuardSide.left.failedOffset (publicReady s) ↔ GuardSide.left.failedOffset (publicReady t) := by
    simp only [GuardSide.failedOffset, sl0, sl1, tl0, tl1, same.descriptor]
  have leftLength : GuardSide.left.failedLength (publicReady s) ↔ GuardSide.left.failedLength (publicReady t) := by
    simp only [GuardSide.failedLength, sl0, sl1, sl2, tl0, tl1, tl2, same.descriptor]
  have rightOffset : GuardSide.right.failedOffset (publicReady s) ↔ GuardSide.right.failedOffset (publicReady t) := by
    simp only [GuardSide.failedOffset, sr0, sr1, tr0, tr1, same.descriptor]
  simp only [mismatchSites, guardSites, GuardSide.sites, bad, leftOffset, leftLength, rightOffset, publicJob]

theorem trace_public {base : Val} {s t : Cpu} (es : Entry base s) (et : Entry base t)
    (same : SamePublic s t) : trace base s = trace base t := by
  have lens := congrArg ByteEquality.X86_64.Descriptor.count same.descriptor
  have eq : ((descriptor s).count = rightLength s) ↔ ((descriptor t).count = rightLength t) := by
    rw [lens, same.rightLength]
  by_cases matchLen : (descriptor s).count = rightLength s
  · have desc := (rewriteDescriptor es).trans (same.descriptor.trans (rewriteDescriptor et).symm)
    have leafTrace := ByteEquality.X86_64.equal.publicTrace (callee base) _ _ es.leaf et.leaf
      desc same.jobBase same.leftBase same.rightBase same.resultBase
      (congrArg (fun sp : Val => sp - 16#64) same.stack)
    simp only [trace, if_pos matchLen, if_pos (eq.mp matchLen), entryLog, exitLog,
      same.jobBase, same.resultBase, same.stack, leafTrace]
  · simp only [trace, if_neg matchLen, if_neg (fun h => matchLen (eq.mpr h)),
      same.jobBase, same.resultBase, same.stack, mismatch_public same]

#print axioms traced_invocation
#print axioms trace_public

end Libp2p.ByteComparison.X86_64
