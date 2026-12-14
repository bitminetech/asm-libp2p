import Proofs.MsIsX86_64Schedule

namespace Libp2p.MsIs.X86_64

open X86 Discv5.Baseline
open VarintLength.X86_64 (ambient)
open MplexHeader (Span)
open MplexHeader.X86_64.Memory (Agree)

set_option linter.unusedSimpArgs false

private theorem stepKept (s : Cpu) (j : Fin 21) (live : s.ms = none) :
    Saved s (step instructions[j.val]! s) ∧ ambient (step instructions[j.val]! s) = ambient s := by
  have fits := j.isLt
  have cases : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 ∨
      j.val = 6 ∨ j.val = 7 ∨ j.val = 8 ∨ j.val = 9 ∨ j.val = 10 ∨ j.val = 11 ∨
      j.val = 12 ∨ j.val = 13 ∨ j.val = 14 ∨ j.val = 15 ∨ j.val = 16 ∨ j.val = 17 ∨
      j.val = 18 ∨ j.val = 19 ∨ j.val = 20 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [h]
    simp only [instructions, sites, List.map_cons, List.map_nil, List.getElem!_cons_succ,
      List.getElem!_cons_zero]
    simp [Saved, ambient, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.writeOperand, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.setRipChecked, Regs.set, Cpu.push,
      Cpu.undefBit, Cpu.writeMem, Cpu.readMem, Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset,
      apply_ite, Cpu.halt, live, Regs.set]
  all_goals
    repeat' (first | split | simp_all)

theorem Run.kept {base : Val} {es : List Event} {s t : Cpu} (steps : Run base es s t) :
    Saved s t ∧ ambient t = ambient s := by
  induction steps with
  | done => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  | @next initial mid obs rest final head _ later =>
    have edge : Saved initial mid ∧ ambient mid = ambient initial := by
      cases head with
      | wrapper one =>
        cases one with
        | site j live _ _ => exact stepKept _ j live
      | compare one =>
        obtain ⟨a, b, c, d, e, f, _, _⟩ := one.saves
        exact ⟨⟨a, b, c, d, e, f⟩, one.ambient⟩
    obtain ⟨⟨a, b, c, d, e, f⟩, ambient₁⟩ := edge
    obtain ⟨⟨g, h, i, j, k, l⟩, ambient₂⟩ := later
    exact ⟨⟨g.trans a, h.trans b, i.trans c, j.trans d, k.trans e, l.trans f⟩,
      ambient₂.trans ambient₁⟩

theorem serial {base : Val} {s : Cpu} (entry : Entry base s) :
    ∃ t, Run base (trace base s) s t ∧ t.mem.readSize .q s.regs.rcx = result s ∧
      t.regs.rax = 0 ∧ t.rip = returnAddress s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧
      t.mem = (if (count s).toNat ≤ maximumComparedBytes then smallMemory base s else clearResult s) := by
  by_cases small : (count s).toNat ≤ maximumComparedBytes
  · simpa only [if_pos small] using smallInvocation entry small
  · obtain ⟨t, run, memory, status, pc, live, stack⟩ := largeInvocation entry small
    have out : t.mem.readSize .q s.regs.rcx = result s := by
      rw [memory, outOnLarge small]
      exact readSize_writeSize_q _ _ _
    exact ⟨t, run, out, status, pc, live, stack, by rw [if_neg small, memory]⟩

private theorem readOutside {m : Mem} {a p : Val} {word : Val}
    (outside : ¬ Span p 8 a) : (m.writeSize .q p word).read a = m.read a := by
  apply VarintLength.X86_64.writeN_outside
  intro i fits hit
  exact outside ⟨i, fits, hit⟩

theorem memoryFrame {base : Val} {s : Cpu} (entry : Entry base s) {a : Val}
    (stack : ¬ (frame s).Contains a) (out : ¬ (resultRegion s).Contains a) :
    (if (count s).toNat ≤ maximumComparedBytes then smallMemory base s else clearResult s).read a =
      s.mem.read a := by
  have clear : (clearResult s).read a = s.mem.read a := by
    apply readOutside
    exact fun hit => out (span_contains entry.resultValid hit)
  by_cases small : (count s).toNat ≤ maximumComparedBytes
  · rw [if_pos small]
    let v := calleeInput base s
    have actualArea : ByteComparison.X86_64.frameArea v = nestedLink s := by
      unfold ByteComparison.X86_64.frameArea nestedLink
      rw [compareStack s]
      rfl
    have keep := ByteComparison.X86_64.output_frame (compareEntry entry small)
      (ByteComparison.X86_64.outcome v) (ByteComparison.X86_64.callsLeaf v) a
      (fun hit => stack ((innerPart entry).2 a (actualArea ▸ hit))) out
    change (smallMemory base s).read a = _ at keep
    rw [keep]
    change (callMemory base s).read a = _
    have apart (i : Nat) (fits : i + 8 ≤ 88) :
        ¬ Span ((frame s).base + BitVec.ofNat 64 i) 8 a :=
      fun hit => stack (span_contains (frame_valid entry) (frameWord i fits rfl hit))
    have atJob : job s = (frame s).base + 24#64 := (frameOffset s 24 (by decide)).symm
    have atCall : callStack s = (frame s).base + 16#64 := (frameOffset s 16 (by decide)).symm
    dsimp only [callMemory, jobMemory]
    rw [jobAddress s 8, jobAddress s 16, jobAddress s 24, jobAddress s 32, jobAddress s 40, atJob, atCall]
    rw [readOutside (apart 16 (by decide)), readOutside (apart 64 (by decide)),
      readOutside (apart 56 (by decide)), readOutside (apart 48 (by decide)),
      readOutside (apart 40 (by decide)), readOutside (apart 32 (by decide)),
      readOutside (apart 24 (by decide)), clear]
  · rwa [if_neg small]

macro "mismatchCount" : term => do
  let pre := Lean.Name.num `_private.Proofs.ByteComparisonX86_64Effects 0
  pure (Lean.mkIdent (pre ++ `Libp2p.ByteComparison.X86_64.mismatch_count))

theorem traceBound {base : Val} {s : Cpu} (entry : Entry base s) :
    (trace base s).length ≤ 1210 := by
  by_cases small : (count s).toNat ≤ maximumComparedBytes
  · let v := calleeInput base s
    have limit : (ByteComparison.X86_64.trace (callee base) v).length ≤ 37 + 9 * 128 := by
      by_cases matching : (ByteEquality.X86_64.descriptor v).count = ByteComparison.X86_64.rightLength v
      · have limit := ByteComparison.X86_64.trace_count (compareEntry entry small)
        change (ByteComparison.X86_64.trace (callee base) v).length ≤
          37 + 9 * (ByteEquality.X86_64.descriptor v).count.toNat at limit
        rw [matching] at limit
        change (ByteComparison.X86_64.trace (callee base) v).length ≤
          37 + 9 * (ByteComparison.X86_64.rightLength (calleeInput base s)).toNat at limit
        rw [callRightLength] at limit
        change (count s).toNat ≤ 128 at small
        omega
      · have bound := mismatchCount v
        simp only [ByteComparison.X86_64.trace, if_neg matching, ByteComparison.X86_64.fixedLog_length]
        omega
    simp only [trace, if_pos small, List.length_append, List.length_map, List.length_range,
      List.length_range', List.length_cons, List.length_nil]
    change (ByteComparison.X86_64.trace (callee base) (calleeInput base s)).length ≤ 37 + 9 * 128 at limit
    omega
  · simp [trace, small]

end Libp2p.MsIs.X86_64
