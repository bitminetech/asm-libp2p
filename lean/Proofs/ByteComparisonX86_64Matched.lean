import Proofs.ByteComparisonX86_64Link

namespace Libp2p.ByteComparison.X86_64

open X86
open ByteEquality.X86_64 (descriptor)

structure LeafGeometry (u exemplar : Cpu) : Prop where
  memory : u.mem = exemplar.mem
  jobBase : u.regs.rdi = exemplar.regs.rdi
  leftBase : u.regs.rsi = exemplar.regs.rsi
  rightBase : u.regs.rdx = exemplar.regs.rdx
  resultBase : u.regs.rcx = exemplar.regs.rcx
  stack : u.regs.rsp = exemplar.regs.rsp

theorem LeafGeometry.job {u v : Cpu} (same : LeafGeometry u v) : descriptor u = descriptor v := by
  simp only [descriptor, same.memory, same.jobBase]

theorem LeafGeometry.ret {u v : Cpu} (same : LeafGeometry u v) :
    ByteEquality.X86_64.returnAddress u = ByteEquality.X86_64.returnAddress v := by
  simp only [ByteEquality.X86_64.returnAddress, same.memory, same.stack]

theorem LeafGeometry.entry {base : Val} {u v : Cpu} (same : LeafGeometry u v)
    (entry : ByteEquality.X86_64.Entry base v) (pc : u.rip = ByteEquality.X86_64.sitePC base 0)
    (live : u.ms = none) : ByteEquality.X86_64.Entry base u := by
  have jobArea : ByteEquality.X86_64.jobRegion u = ByteEquality.X86_64.jobRegion v := by
    simp [ByteEquality.X86_64.jobRegion, same.jobBase]
  have leftArea : ByteEquality.X86_64.leftRegion u = ByteEquality.X86_64.leftRegion v := by
    simp [ByteEquality.X86_64.leftRegion, same.leftBase, same.job]
  have rightArea : ByteEquality.X86_64.rightRegion u = ByteEquality.X86_64.rightRegion v := by
    simp [ByteEquality.X86_64.rightRegion, same.rightBase, same.job]
  have resultArea : ByteEquality.X86_64.resultRegion u = ByteEquality.X86_64.resultRegion v := by
    simp [ByteEquality.X86_64.resultRegion, same.resultBase]
  have stackArea : ByteEquality.X86_64.stackRegion u = ByteEquality.X86_64.stackRegion v := by
    simp [ByteEquality.X86_64.stackRegion, same.stack]
  exact
    { pc := pc
      live := live
      imageLoaded := by rw [same.memory]; exact entry.imageLoaded
      branchPC := entry.branchPC
      returnCanonical := by rw [same.ret]; exact entry.returnCanonical
      returnOutside := by rw [same.ret]; exact entry.returnOutside
      stackAlign := by rw [same.stack]; exact entry.stackAlign
      jobAlign := by rw [same.jobBase]; exact entry.jobAlign
      leftAlign := by rw [same.leftBase]; exact entry.leftAlign
      rightAlign := by rw [same.rightBase]; exact entry.rightAlign
      resultAlign := by rw [same.resultBase]; exact entry.resultAlign
      jobFit := by rw [jobArea]; exact entry.jobFit
      leftFit := by rw [leftArea]; exact entry.leftFit
      rightFit := by rw [rightArea]; exact entry.rightFit
      resultFit := by rw [resultArea]; exact entry.resultFit
      stackFit := by rw [stackArea]; exact entry.stackFit
      outputApartJob := by rw [resultArea, jobArea]; exact entry.outputApartJob
      outputApartLeft := by rw [resultArea, leftArea]; exact entry.outputApartLeft
      outputApartRight := by rw [resultArea, rightArea]; exact entry.outputApartRight
      codeApart := by rw [same.resultBase]; exact entry.codeApart
      returnApart := by rw [same.stack, same.resultBase]; exact entry.returnApart }

theorem LeafGeometry.outcome {u v : Cpu} (same : LeafGeometry u v) :
    ByteEquality.X86_64.outcome u = ByteEquality.X86_64.outcome v := by
  have job := same.job
  unfold ByteEquality.X86_64.outcome
  simp only [ByteEquality.X86_64.leftRegion, ByteEquality.X86_64.rightRegion, job,
    same.memory, same.leftBase, same.rightBase]

private theorem leafGeometry {base : Val} {s q u : Cpu}
    (dMem : q.mem = s.mem)
    (dRegs : q.regs = {s.regs with rsp := s.regs.rsp - 8#64, r8 := (descriptor s).count, r9 := rightLength s})
    (regs : u.regs = {q.regs with rsp := q.regs.rsp - 8#64})
    (mem : u.mem = q.mem.writeSize .q (q.regs.rsp - 8#64) (sitePC base 21)) :
    LeafGeometry u (leafInput base s) := by
  have sp : q.regs.rsp - 8#64 = callSlot s := by
    rw [dRegs]
    change s.regs.rsp - 8#64 - 8#64 = s.regs.rsp - 16#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, sp, dMem]
    rfl
  · rw [regs, dRegs]; rfl
  · rw [regs, dRegs]; rfl
  · rw [regs, dRegs]; rfl
  · rw [regs, dRegs]; rfl
  · rw [regs]
    exact sp

def Cleared (s : Cpu) : Prop := s.regs.r8 = 0#64 ∧ s.regs.r9 = 0#64

theorem finish {base : Val} {s u : Cpu} (entry : Entry base s) (calls : Bool)
    (pc : u.rip = sitePC base 21) (live : u.ms = none)
    (mem : u.mem = resultMemory base s (outcome s) calls)
    (stack : u.regs.rsp = s.regs.rsp - 8#64) (status : u.regs.rax = statusWord (outcome s)) :
    ∃ t, Run base [21, 22] u t ∧ t.rip = returnAddress s ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8#64 ∧ t.mem = resultMemory base s (outcome s) calls ∧
      t.regs.rax = statusWord (outcome s) ∧ (Cleared u → Cleared t) := by
  have pop : u.regs.rsp + 8#64 = s.regs.rsp := by rw [stack, BitVec.sub_add_cancel]
  have address : u.mem.readSize .q (u.regs.rsp + 8#64) = returnAddress s := by
    rw [pop, mem]
    exact result_keeps_return entry (outcome s) calls
  have target : canonical (u.mem.readSize .q (u.regs.rsp + 8#64)) = true := by
    rw [address]
    exact entry.canonicalReturn
  have image : ImageLoaded base u.mem := by rw [mem]; exact result_keeps_image entry _ calls
  obtain ⟨t, last, ret, running, regs, keep⟩ := return_step image live pc target
  refine ⟨t, last, ret.trans address, running, ?_, keep.trans mem, ?_, ?_⟩
  · rw [regs]
    change (u.regs.rsp + 8#64) + 8#64 = _
    rw [pop]
  · rw [regs]
    exact status
  · simp only [Cleared, regs]
    exact id

theorem matched {base : Val} {s : Cpu} (entry : Entry base s)
    (matching : (descriptor s).count = rightLength s) :
    ∃ u v t, Run base [0, 1, 2, 3, 4, 20] s u ∧
      ByteEquality.X86_64.Serial (callee base) u v ∧ Run base [21, 22] v t ∧
      t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.mem = resultMemory base s (outcome s) true ∧ t.regs.rax = statusWord (outcome s) ∧
      LeafGeometry u (leafInput base s) ∧ v.regs.rsp = s.regs.rsp - 8#64 ∧
      ByteEquality.X86_64.Entry (callee base) u ∧
      ((ByteEquality.X86_64.descriptor s).toJob.Valid → Cleared t) := by
  obtain ⟨q, front, dPC, dMem, dLive, dRegs⟩ :=
    dispatch entry.image entry.live entry.pc (entry.canonicalPC 20)
  rw [if_pos matching] at dPC
  have image : ImageLoaded base q.mem := by rw [dMem]; exact entry.image
  obtain ⟨u, link, linkPC, linkLive, linkRegs, linkMem⟩ :=
    call_step image dLive dPC entry.canonicalCallee
  have shape := leafGeometry dMem dRegs linkRegs linkMem
  have leafPC : u.rip = ByteEquality.X86_64.sitePC (callee base) 0 := by
    rw [linkPC]
    exact (BitVec.add_zero _).symm
  have leaf := shape.entry entry.leaf leafPC linkLive
  obtain ⟨v, _, body, abi, out, st, scrub, _⟩ := ByteEquality.X86_64.execution leaf
  have pc : v.rip = sitePC base 21 := abi.1.trans (shape.ret.trans (leaf_return base s))
  have rsp : v.regs.rsp = s.regs.rsp - 8#64 := by
    have stackFrom := abi.2.2.1
    change v.regs.rsp = u.regs.rsp + 8#64 at stackFrom
    rw [stackFrom, shape.stack]
    change s.regs.rsp - 16#64 + 8#64 = _
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have result : v.mem = resultMemory base s (outcome s) true := by
    rw [out, ByteEquality.X86_64.resultMemory, shape.outcome, leaf_outcome entry matching]
    cases outcome s <;> simp only [resultMemory, resultAt, if_true, shape.memory, shape.resultBase] <;> rfl
  have code : v.regs.rax = statusWord (outcome s) := by
    rw [st, ByteEquality.X86_64.expectedStatus, shape.outcome, leaf_outcome entry matching]
    rfl
  obtain ⟨t, back, final⟩ := finish entry true pc abi.2.1 result rsp code
  obtain ⟨ret, live, stack, bytes, status, cleared⟩ := final
  refine ⟨u, v, t, front.trans link, body, back, ret, live, stack, bytes, status, shape, rsp, leaf, ?_⟩
  intro valid
  have acceptable : (descriptor u).toJob.Valid := by
    rw [shape.job, rewriteDescriptor entry]
    exact valid
  have h := scrub acceptable
  exact cleared ⟨h.1, h.2.1⟩

#print axioms matched

end Libp2p.ByteComparison.X86_64
