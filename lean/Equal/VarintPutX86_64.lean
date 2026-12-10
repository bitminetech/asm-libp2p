import Requirements.VarintPutX86_64

namespace Libp2p.VarintPut.X86_64
open X86

private def serial (base : Val) (s : Cpu) (entry : Entry base s) :=
  actual_trace_reference_frame base s entry.loaded entry.running entry.pc entry.loopTarget
    entry.exitTarget entry.codeSeparate entry.stackSeparate entry.returnTarget entry.returnOutside

private theorem outside_frame {s t : Cpu} (frame : ∀ a, (∀ j < 24, a ≠ s.regs.rsi + BitVec.ofNat 64 j) →
    t.mem.read a = s.mem.read a) : ∀ a, ¬ Region s.regs.rsi 24 a → t.mem.read a = s.mem.read a :=
  fun a outside => frame a (fun j hj hit => outside ⟨j, hj, hit⟩)

private theorem effects {base : Val} {s t : Cpu} (entry : Entry base s) (run : Run base s t)
    (footprint : ∀ event ∈ callTrace base s, Within (CallRead s) (Region s.regs.rsi 24) event) :
    ambient t = ambient s := by
  apply run.preserves_ambient entry.loaded
  intro event member a n write i hi j hj
  obtain ⟨k, hk, eq⟩ := (footprint event member).2 a n write j hj
  rw [eq]
  exact entry.codeSeparate i hi k hk

private theorem output_congr {s : Cpu} {m n : Mem}
    (same : ∀ a, Region s.regs.rsi 24 a → m.read a = n.read a) (out : Output s n) : Output s m := by
  refine ⟨fun i hi => (same _ ⟨i, by omega, rfl⟩).trans (out.1 i hi), ?_⟩
  intro i hi
  exact (same _ ⟨8 + i, by omega, by simp [BitVec.ofNat_add, BitVec.add_assoc]⟩).trans (out.2 i hi)

theorem equal : Discv5.Baseline.Equal requirements := by
  constructor
  · intro base s entry
    obtain ⟨_, run, _, memory, status, _⟩ := serial base s entry
    exact ⟨_, run, status, memory ▸ resultMemory_output s⟩
  · intro base s entry
    obtain ⟨_, run, _, _, _, stack, ret, running, regs, _⟩ := serial base s entry
    exact ⟨_, run, regs, stack, ret, running⟩
  · intro base s entry
    obtain ⟨_, run, footprint, _, _, _, _, _, _, frame⟩ := serial base s entry
    exact ⟨_, run, footprint, outside_frame frame⟩
  · intro base s entry
    obtain ⟨bound, run, _, _, _, _, ret, _⟩ := serial base s entry
    exact ⟨_, run, bound, ret⟩
  · intro base s entry slots size allowed
    obtain ⟨_, schedule⟩ := actual_scheduled_reference base s entry.loaded entry.running entry.pc
      entry.loopTarget entry.exitTarget entry.codeSeparate entry.stackSeparate entry.returnTarget entry.returnOutside
    obtain ⟨final, run, status, stack, ret, running, regs, output, frame⟩ := schedule slots size
      (fun w hw i hi hit => (allowed w hw).1 ⟨i, hi, hit.symm⟩)
      (fun w hw => (allowed w hw).2.1) (fun w hw => (allowed w hw).2.2)
    exact ⟨final, run, status, stack, ret, running, regs, output_congr output (resultMemory_output s), frame⟩
  · intro base s t first second input out stack data
    obtain ⟨_, sr, _⟩ := serial base s first
    obtain ⟨_, tr, _⟩ := serial base t second
    exact ⟨_, _, sr, tr, by unfold callTrace; rw [data, input, out, stack]⟩
  · intro base s entry
    obtain ⟨_, run, footprint, memory, _, _, _, _, _, frame⟩ := serial base s entry
    exact ⟨_, run, memory ▸ resultMemory_output s, effects entry run footprint, outside_frame frame⟩
  · refine ⟨by decide +kernel, by decide +kernel, encoded_extents, ?_⟩
    intro base s entry
    obtain ⟨bound, run, _, _, _, _, ret, _⟩ := serial base s entry
    exact ⟨_, run, bound, ret⟩
  · intro base s entry
    obtain ⟨_, run, footprint, _⟩ := serial base s entry
    exact ⟨_, run, effects entry run footprint⟩

end Libp2p.VarintPut.X86_64
