import Requirements.VarintLengthX86_64Equal
import Proofs.VarintLengthX86_64Concurrency

namespace Libp2p.VarintLength.X86_64
open X86

private theorem witness (base : Val) (s : Cpu) (entry : Entry base s) :
    ∃ final trace, Run base s final ∧ trace.length ≤ 52 ∧
      Replay base (s.mem.readSize .q s.regs.rsp) s trace final ∧
      final.mem = s.mem.writeSize .q s.regs.rsi (BitVec.ofNat 64 (value s)) ∧
      final.regs.rax = 0 ∧ final.regs.rsp = s.regs.rsp + 8 ∧ Preserved final.regs s.regs ∧
      final.rip = s.mem.readSize .q s.regs.rsp ∧ final.ms = none ∧ ambient final = ambient s := by
  obtain ⟨final, trace, bound, replay, exactTrace, output, status, stack, regs, ret, fault⟩ :=
    invoke_refinement_trace base s entry.loaded entry.running entry.pc entry.loopTarget entry.exitTarget
      entry.returnTarget entry.returnSeparate entry.codeSeparate entry.returnOutside
  have frame : ∀ e ∈ callTrace base s, ∀ p n, e.write = some (p,n) →
      ∀ i < image.length, ∀ j < n, base + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
    intro e member p n write i hi j hj
    have foot := (callTrace_footprint base s e member).2
    rcases foot with absent | present
    · rw [absent] at write; contradiction
    · rw [present] at write; cases write; exact entry.codeSeparate i hi j hj
  have env := exactTrace.ambient entry.loaded frame
  exact ⟨final, trace, exactTrace, bound, replay, output, status, stack, regs, ret, fault, env⟩

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨f, trace, run, bound, replay, output, status, rest⟩ := witness base s entry
    exact ⟨f, run, output, by rw [output, read_write_word], status⟩
  · intro base s entry
    obtain ⟨f, trace, run, bound, replay, output, status, stack, regs, ret, fault, env⟩ := witness base s entry
    exact ⟨f, run, regs, stack, ret, fault⟩
  · intro base s entry
    obtain ⟨f, trace, run, bound, replay, output, rest⟩ := witness base s entry
    exact ⟨f, run, output, callTrace_footprint base s⟩
  · intro base s entry
    obtain ⟨f, trace, run, bound, replay, rest⟩ := witness base s entry
    exact ⟨f, trace, run, bound, replay⟩
  · intro base s t events run loaded slots size code frame read write
    exact retires_schedule run loaded slots size code frame read write
  · intro base s t es et input output stack contents
    obtain ⟨sf, strace, sr, srest⟩ := witness base s es
    obtain ⟨tf, ttrace, tr, trest⟩ := witness base t et
    exact ⟨sf, tf, sr, tr, callTrace_public base s t input output stack contents⟩
  · intro base s entry
    obtain ⟨f, trace, run, bound, replay, output, status, stack, regs, ret, fault, env⟩ := witness base s entry
    exact ⟨f, run, output, env⟩
  · refine ⟨by decide, by decide, ?_⟩
    intro base s entry
    obtain ⟨f, trace, run, bound, replay, rest⟩ := witness base s entry
    exact ⟨f, trace, run, bound, replay⟩
  · intro base s entry
    obtain ⟨f, trace, run, bound, replay, output, status, stack, regs, ret, fault, env⟩ := witness base s entry
    exact ⟨f, run, env⟩

end Libp2p.VarintLength.X86_64
