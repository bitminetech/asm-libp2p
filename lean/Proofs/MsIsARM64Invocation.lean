import Proofs.MsIsARM64Return
import Proofs.MsIsARM64Reference

namespace Libp2p.MsIs.ARM64

open Arm64 Discv5.Baseline
open ByteEquality.ARM64 (Event)
open MplexHeader (Span Disjoint subspan)
open MplexHeader.ARM64.Memory (Agree)
open VarintLength.ARM64 (read64_after_write64)

set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

theorem LocalRun.prepend {base : Address} {s t u : State} {es tail : List Event}
    (localSteps : LocalRun base s es t) (rest : Run base tail t u) : Run base (es ++ tail) s u := by
  induction localSteps with
  | done => exact rest
  | next head _ ih => exact .next (.wrapper head) (ih rest)

theorem prependCompare {base : Address} {s t u : State} {es tail : List Event}
    (call : ByteComparison.ARM64.Path (callee base) es s t) (rest : Run base tail t u) :
    Run base (es ++ tail) s u := by
  induction call with
  | done => exact rest
  | next head _ ih => exact .next (.compare head) (ih rest)

def finalMemory (base : Address) (s : State) : Memory :=
  let v := calleeInput base s
  if (count s).toNat ≤ maximumComparedBytes then
    ByteComparison.ARM64.outputMemory v (ByteComparison.ARM64.outcome v)
  else written s 3

theorem comparatorAgrees {base : Address} {s : State} {p : Address} {n : Nat}
    (withoutFrame : Disjoint p n (protectedStack s).base 16) (withoutOut : Disjoint p n (output s) 8) :
    let v := calleeInput base s
    Agree (ByteComparison.ARM64.outputMemory v (ByteComparison.ARM64.outcome v))
      (written s 9) p n := by
  let v := calleeInput base s
  have frameApart : Disjoint p n (ByteComparison.ARM64.frameBase v) 16 := by
    rw [callFrame]
    exact withoutFrame
  exact (ByteComparison.ARM64.output_agree v (ByteComparison.ARM64.outcome v) withoutOut).trans
    (ByteComparison.ARM64.frame_preserves frameApart)

theorem outputSaved {base : Address} {s : State} (e : Entry base s) (n : Bool) :
    (written s (if n then 9 else 3)).read64 (output s) = 0 := by
  have safe (i : Fin 10) : Disjoint (output s) 8 (stackWord s i.val) 8 :=
    fun a f g => stackWordSeparate e i a g f
  cases n
  · exact read64_after_write64 _ _ _
  · apply savedWrite s [(stackWord s 2, s.readReg64 .x29), (stackWord s 3, s.readReg64 .lr)]
      [(stackWord s 4, 136), (stackWord s 5, header s), (stackWord s 6, count s),
        (stackWord s 7, 0), (stackWord s 8, held s - header s), (stackWord s 9, count s)]
      (output s, 0)
    intro w present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with h | h | h | h | h | h
    · rw [h]; exact safe 4
    · rw [h]; exact safe 5
    · rw [h]; exact safe 6
    · rw [h]; exact safe 7
    · rw [h]; exact safe 8
    · rw [h]; exact safe 9

theorem smallResult {base : Address} {s : State} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) :
    (finalMemory base s).read64 (output s) = result s := by
  let v := calleeInput base s
  have equality := callOutcome e small
  unfold finalMemory
  simp only [if_pos small]
  change (ByteComparison.ARM64.outputMemory v (ByteComparison.ARM64.outcome v)).read64 (output s) = _
  cases report : ByteComparison.ARM64.outcome v with
  | none =>
    have noOverlap : Disjoint (output s) 8 (ByteComparison.ARM64.frameBase v) 16 :=
      callStackApart e e.resultValid (by simp)
    have out := (ByteComparison.ARM64.frame_preserves (s := v) noOverlap).read64
    change (ByteComparison.ARM64.frameMemory v).read64 (output s) = _
    rw [out]
    change (written s 9).read64 (output s) = _
    have simple : ByteEquality.ARM64.resultValue ((ByteComparison.ARM64.outcome v).getD false) = result s := equality
    rw [report] at simple
    exact (outputSaved e true).trans simple
  | some bit =>
    change ((ByteComparison.ARM64.frameMemory v).write64 (output s)
      (ByteEquality.ARM64.resultValue bit)).read64 (output s) = _
    rw [read64_after_write64]
    change ByteEquality.ARM64.resultValue ((ByteComparison.ARM64.outcome v).getD false) = result s at equality
    rw [report] at equality
    exact equality

theorem largeResult {base : Address} {s : State} (e : Entry base s)
    (large : ¬ (count s).toNat ≤ maximumComparedBytes) :
    (finalMemory base s).read64 (output s) = result s := by
  unfold finalMemory result isMatch
  rw [if_neg large, dif_neg (fun h => large h.2.2.2.2.1)]
  exact outputSaved e false

theorem smallRest {base : Address} {s v : State} (e : Entry base s)
    (small : (count s).toNat ≤ maximumComparedBytes) (mem : v.mem = finalMemory base s) :
    ImageLoaded base v.mem ∧
      v.mem.canRead (stackWord s 2) 8 = true ∧ v.mem.canRead (stackWord s 3) 8 = true ∧
      v.mem.read64 (stackWord s 2) = s.readReg64 .x29 ∧
      v.mem.read64 (stackWord s 3) = s.readReg64 .lr := by
  have frame (i : Fin 10) (above : 2 ≤ i.val) : Disjoint (stackWord s i.val) 8 (protectedStack s).base 16 := by
    intro a inSlot low
    have upper : Span ((protectedStack s).base + 16#64) 64 a := by
      have eq : stackWord s i.val = (protectedStack s).base + 16#64 +
          BitVec.ofNat 64 (8 * i.val - 16) := by
        rw [stackAt s i.val above]
        have root : (protectedStack s).base + 16#64 = frameEnd s :=
          ((stackAt s 2 (by decide)).trans (BitVec.add_zero _))
        rw [root]
      rw [eq] at inSlot
      exact subspan (by have := i.isLt; omega) inSlot
    exact MplexHeader.partition (left := 16) (right := 64) (by decide) a low upper
  have body (i : Fin 10) (above : 2 ≤ i.val) :
      Agree v.mem (written s 9) (stackWord s i.val) 8 := by
    rw [mem]
    unfold finalMemory
    rw [if_pos small]
    exact comparatorAgrees (frame i above) (stackWordSeparate e i)
  have r0 : v.mem.canRead (stackWord s 2) 8 = true :=
    (body 2 (by decide)).canRead.trans (callReadable e 2)
  have r1 : v.mem.canRead (stackWord s 3) 8 = true :=
    (body 3 (by decide)).canRead.trans (callReadable e 3)
  have k0 := (body 2 (by decide)).read64.trans (saved base s e 0)
  have k1 := (body 3 (by decide)).read64.trans (saved base s e 1)
  refine ⟨?_, r0, r1, k0, k1⟩
  have listed := returnRegion base
  have fit := e.validCode _ listed
  have stack := stackSeparate e (List.mem_append_right _ listed) fit
  have out := outputSeparate e (List.mem_append_right _ listed) fit
  have limited : Disjoint base 80 (protectedStack s).base 16 := by
    intro a code ⟨i, hi, eq⟩
    exact stack a code ⟨i, by omega, eq⟩
  rw [mem]
  unfold finalMemory
  rw [if_pos small]
  have agree := comparatorAgrees (base := base) limited out
  intro i
  have part := agree.subspan (offset := 4 * i.val) (size := 4)
    (by have := i.isLt; omega)
  obtain ⟨al, exe, word⟩ := writtenWrapper e 9 i
  exact ⟨al, part.canExec.trans exe, part.read32.trans word⟩

theorem serial {base : Address} {s : State} (e : Entry base s) :
    ∃ t, Run base (trace base s) s t ∧ t.pc = s.readReg64 .lr ∧ t.status = .Running ∧
      t.sp = s.sp ∧ t.readReg64 .x29 = s.readReg64 .x29 ∧ t.readReg64 .lr = s.readReg64 .lr ∧
      t.mem = finalMemory base s ∧ t.readReg64 .x0 = 0 ∧ t.mem.read64 (output s) = result s := by
  by_cases small : (count s).toNat ≤ maximumComparedBytes
  · have entry := compareEntry e small
    obtain ⟨u, compare, _, pc, live, sp, _, _, mem, _⟩ := ByteComparison.ARM64.invocation entry
    have mem' : u.mem = finalMemory base s := by
      unfold finalMemory
      rwa [if_pos small]
    obtain ⟨img, r0, r1, w0, w1⟩ := smallRest e small mem'
    obtain ⟨t, back, ret, live', sp', fp', lr', mem'', status⟩ := restorePath e img
      (live.trans e.live) pc sp r0 r1 w0 w1
    have run := (prefixAndCall e small).prepend (prependCompare compare.path (back.prepend (.done t)))
    have final := mem''.trans mem'
    exact ⟨t, by simpa only [trace, if_pos small, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.append_nil] using run,
      ret, live', sp', fp', lr', final, status, final.symm ▸ smallResult e small⟩
  · let u := (front base s 5).setPC (nextPC base s)
    have pc : u.pc = resume base := by
      change nextPC base s = _
      exact if_pos (Nat.lt_of_not_ge small)
    have img : ImageLoaded base u.mem := writtenWrapper e 3
    have r0 : u.mem.canRead (stackWord s 2) 8 = true := writtenReadable s 3 _ _ (e.stackReadable 2)
    have r1 : u.mem.canRead (stackWord s 3) 8 = true := writtenReadable s 3 _ _ (e.stackReadable 3)
    have saved := savedPrefix e
    obtain ⟨t, back, ret, live, sp, fp, lr, mem, status⟩ :=
      restorePath e img e.live pc rfl r0 r1 saved.1 saved.2
    have run := (prefixRun e).prepend (back.prepend (.done t))
    have final : t.mem = finalMemory base s := by
      rw [mem, finalMemory, if_neg small]
      rfl
    exact ⟨t, by simpa only [trace, if_neg small, List.append_nil, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append] using run, ret, live, sp, fp, lr, final, status,
      final.symm ▸ largeResult e small⟩

end Libp2p.MsIs.ARM64
