import Proofs.OutDropX86_64Memory

namespace Libp2p.OutDrop.X86_64

open X86
open MplexHeader (Span Disjoint)
open MplexHeader.X86_64.Memory (Agree)

set_option maxRecDepth 10000

theorem pushedReturn (base : Val) (s : Cpu) :
    Copy.X86_64.returnAddress (calleeState base s) = resume base :=
  VarintLength.X86_64.read_write_word _ _ _

theorem copyEntry {base : Val} {s : Cpu} (e : Entry base s) :
    Copy.X86_64.Entry (callee base) (calleeState base s) 0 capacity := by
  have mem := savedAgree (base := base) s e.copyFrame
  have returnPC : Span base image.length (resume base) :=
    ⟨99, by decide +kernel, rfl⟩
  have notCode (i : Copy.X86_64.Site) :
      Span (callee base) Copy.X86_64.image.length (Copy.X86_64.sitePC (callee base) i) := by
    exact ⟨Copy.X86_64.offsets[i.val], by revert i; decide +kernel, rfl⟩
  have ds := slotNat e 1
  change (slot s 1).toNat = s.regs.rsp.toNat - 80 + 8 at ds
  have ss := slotNat e 7
  change (slot s 7).toNat = s.regs.rsp.toNat - 80 + 56 at ss
  have fs := slotNat e 0
  have fs : (frame s).toNat = s.regs.rsp.toNat - 80 := by simpa [slot] using fs
  have p := payloadNat e
  have bound := e.stackFits
  have aligned := e.stackAlign
  have stateAlign := e.stateAlign
  have extent := e.stateFits
  have apart {address : Val} (h : Span (frame s) 88 address) :
      ¬ Copy.Within (state s + 8#64).toNat capacity address.toNat := by
    intro bad
    have point := payloadSpan e bad
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at point
    exact e.stateFrame address point h
  have dummy : Span (frame s) 88 (slot s 7) := ⟨56, by decide, rfl⟩
  refine ⟨?_, ?_, e.running, e.copyCanonical, ?_, ?_, ?_, e.descriptorFits, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [calleeState, Copy.X86_64.sitePC, Copy.X86_64.offsets]
  · unfold Copy.X86_64.ImageLoaded Copy.X86_64.memoryImage at *
    refine Eq.trans ?_ e.copyImage
    apply List.map_congr_left
    intro i inside
    change UInt8.ofBitVec ((savedFrame base s).read _) = _
    rw [mem _ ⟨i, List.mem_range.mp inside, rfl⟩]
  · rw [pushedReturn]
    exact e.codeCanonical ⟨99, by decide +kernel⟩
  · intro i eq
    rw [pushedReturn] at eq
    exact e.codeSeparate (resume base) returnPC (eq.symm ▸ notCode i)
  · change (slot s 1).toNat % 8 = 0
    omega
  · change (frame s).toNat % 16 = 8
    omega
  · change (frame s).toNat + 8 < 2^64
    omega
  · intro eq
    apply apart dummy
    change slot s 7 = state s + 8#64 at eq
    rw [eq]
    unfold Copy.Within capacity
    omega
  · exact fun _ => apart dummy
  · rw [descriptor]
    rfl
  · rw [descriptor]
    rfl
  · rw [descriptor]
    change Copy.Layout (Copy.WordJob.toJob _) (slot s 7).toNat (state s + 8#64).toNat
    refine ⟨by omega, by omega, by simpa using (show (slot s 7).toNat < 2^64 from (slot s 7).isLt),
      ?_, Or.inr (Or.inr rfl)⟩
    change (state s + 8#64).toNat + capacity < 2^64
    omega
  · intro i hi bad
    have point := payloadSpan e bad
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at point
    exact e.stateCopy _ point ⟨i, hi, rfl⟩
  · intro i hi
    exact apart ⟨i, by omega, rfl⟩
  · intro i hi
    apply apart
    refine ⟨8+i, by omega, ?_⟩
    change slot s 1 + BitVec.ofNat 64 i = frame s + BitVec.ofNat 64 (8+i)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    rfl

theorem exactJob (base : Val) (s : Cpu) (valid : accepts (length s) (count s)) :
    (Copy.X86_64.readJob (calleeState base s)).toJob = job (length s) (count s) := by
  rw [descriptor]
  have fit : length s-count s < 2^64 := by
    have h := valid.2
    unfold capacity at h
    omega
  simp [Copy.WordJob.toJob, job, capacity, count, BitVec.toNat_ofNat, show length s - (s.mem.readSize .q (input s)).toNat < 18446744073709551616 from fit]

theorem invoke {base : Val} {s : Cpu} (e : Entry base s)
    (valid : accepts (length s) (count s)) :
    ∃ t, Retires base (Copy.X86_64.Trace (calleeState base s)) (calleeState base s) t ∧
      t.rip = resume base ∧ t.regs.rax = 0 ∧
      Copy.X86_64.ABIFrame (calleeState base s) t ∧ t.ms = none ∧
      Copy.X86_64.Shadow t.mem
        (Copy.runJob (Copy.X86_64.byteView (savedFrame base s))
          (job (length s) (count s)) (slot s 7).toNat (state s + 8#64).toNat).2 := by
  let f := calleeState base s
  have boundary := copyEntry e
  obtain ⟨t, run, _, pc, stat, frame, live, shadow⟩ := Copy.X86_64.invokeReference
    boundary.imageLoaded boundary.live boundary.pc boundary.codePC boundary.canReturn
    boundary.returnOutside boundary.layout
    (fun i h => boundary.stateMatch.symm ▸ boundary.codeSeparate i h)
    (fun i h => boundary.stateMatch.symm ▸ boundary.stackSeparate i h)
  obtain ⟨events, seen⟩ := run.observe pc boundary.returnOutside
  have trace : events = Copy.X86_64.Trace f := seen.events
  have code : (Copy.X86_64.expected f).1 = 0 := by
    unfold Copy.X86_64.expected
    rw [exactJob base s valid, Copy.runJob, copy_plan valid]
  have lifted := liftCopy (base := base) seen
  rw [trace] at lifted
  refine ⟨t, lifted, pc.trans (pushedReturn base s), ?_, frame, live, ?_⟩
  · rw [stat, code]; rfl
  · unfold Copy.X86_64.expected at shadow
    rw [exactJob base s valid] at shadow
    exact shadow

end Libp2p.OutDrop.X86_64
