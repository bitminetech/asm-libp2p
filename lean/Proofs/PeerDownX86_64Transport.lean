import Proofs.CopyX86_64Equal
import Proofs.PeerDownX86_64JobFrame

namespace Libp2p.Copy.X86_64

open X86
open Libp2p.VarintPut.X86_64 (Observation StateEq applyStateWrites)

theorem executeForPeerDown {base : Val} {s : Cpu} {src dst : Nat} (e : Entry base s src dst) :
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

def extraState (s : Cpu) := (s.fsBase,s.gsBase,s.xmm,s.mxcsr,s.mmx)
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false in
theorem extraStep (s : Cpu) (live : s.ms = none) (site : Site) :
    extraState (step instructions[site.val]! s) = extraState s := by
  have bound : site.val < 54 := site.isLt
  have cases :
    site.val = 0 ∨ site.val = 1 ∨ site.val = 2 ∨ site.val = 3 ∨ site.val = 4 ∨
    site.val = 5 ∨ site.val = 6 ∨ site.val = 7 ∨ site.val = 8 ∨ site.val = 9 ∨
    site.val = 10 ∨ site.val = 11 ∨ site.val = 12 ∨ site.val = 13 ∨ site.val = 14 ∨
    site.val = 15 ∨ site.val = 16 ∨ site.val = 17 ∨ site.val = 18 ∨ site.val = 19 ∨
    site.val = 20 ∨ site.val = 21 ∨ site.val = 22 ∨ site.val = 23 ∨ site.val = 24 ∨
    site.val = 25 ∨ site.val = 26 ∨ site.val = 27 ∨ site.val = 28 ∨ site.val = 29 ∨
    site.val = 30 ∨ site.val = 31 ∨ site.val = 32 ∨ site.val = 33 ∨ site.val = 34 ∨
    site.val = 35 ∨ site.val = 36 ∨ site.val = 37 ∨ site.val = 38 ∨ site.val = 39 ∨
    site.val = 40 ∨ site.val = 41 ∨ site.val = 42 ∨ site.val = 43 ∨ site.val = 44 ∨
    site.val = 45 ∨ site.val = 46 ∨ site.val = 47 ∨ site.val = 48 ∨ site.val = 49 ∨
    site.val = 50 ∨ site.val = 51 ∨ site.val = 52 ∨ site.val = 53 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    rw [h]
    simp [instructions,extraState,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,
      Cpu.setRipChecked,Cpu.halt,Cpu.undefBit,Cpu.writeMem,Regs.get,Ea.addr,Ea.offset]
    all_goals repeat' first | rfl | split | constructor

theorem extraObserved {b stop sites trace s t} (run : Observed b stop sites trace s t) :
    extraState t = extraState s := by
  induction run with
  | done => rfl
  | @next i s t _ _ _ live _ _ _ ih => exact ih.trans (extraStep s live i)

end Libp2p.Copy.X86_64
