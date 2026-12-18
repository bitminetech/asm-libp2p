import Proofs.CopyX86_64Equal

namespace Libp2p.OnOpenStream.X86_64.CopyFrame
open X86 Copy.X86_64
open Libp2p.VarintPut.X86_64 (Observation)

set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

def ambient (s : Cpu) := (s.fsBase,s.gsBase,s.xmm,s.mxcsr,s.mmx)

theorem untouched (s : Cpu) (running : s.ms = none) (i : Site) :
    ambient (step instructions[i.val]! s) = ambient s := by
  obtain ⟨i,hi⟩ := i
  change i < 54 at hi
  have idx : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 := by omega
  rcases idx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl

  all_goals
    simp [ambient,instructions,X86.step, Cpu.stopped, running, Op.lockIllegal, Operand.locked, wellFormed2,
      Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Ea.addr, Ea.offset,
      Regs.get, Cpu.popValue, Cpu.setRip, Cpu.writeMem,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
      Cpu.setRipChecked,Cpu.halt]
    all_goals repeat' split
    all_goals exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem preserved {b stop : Val} {s t : Cpu} {sites : List Site} {es : List Observation}
    (run : Observed b stop sites es s t) : ambient t = ambient s := by
  induction run with
  | done => rfl
  | next _ live _ _ _ ih => exact ih.trans (untouched _ live _)

theorem compactExecution {base : Val} {s : Cpu} {src dst : Nat} (e : Entry base s src dst) :
    ∃ t, Run base (callSites s) s t ∧ Serial base s t ∧
      BeforeReturn base (returnAddress s) (callSites s).length s t ∧ ABI s t ∧ Result s t ∧
      t.mem = outcomeMemory s ∧ (Trace s).map Observation.access = callAccess s := by
  obtain ⟨t, run, first, pc, status, frame, live, memory, access⟩ :=
    invoke e.imageLoaded e.live e.pc e.codePC e.canReturn e.returnOutside
      (fun _ _ _ => payloadRightsFromLayout e.layout
        (fun i h => e.stateMatch.symm ▸ e.codeSeparate i h)
        (fun i h => e.stateMatch.symm ▸ e.stackSeparate i h))
  obtain ⟨events, observed⟩ := run.observe pc e.returnOutside
  have logged : Serial base s t := by
    unfold Serial Trace
    rw [← observed.events]
    exact observed
  obtain ⟨statusEq, shadow⟩ := outcomeReference e.layout
  exact ⟨t, run, logged, first, ⟨pc, live, frame⟩,
    ⟨status.trans (congrArg (BitVec.ofNat 64) statusEq), memory.symm ▸ shadow⟩, memory, access⟩


end Libp2p.OnOpenStream.X86_64.CopyFrame
