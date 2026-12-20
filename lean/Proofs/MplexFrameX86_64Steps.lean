import Proofs.MplexFrameX86_64StepsPart5
import Proofs.MplexFrameX86_64StepsPart4
import Proofs.MplexFrameX86_64StepsPart3
import Proofs.MplexFrameX86_64StepsPart2
import Proofs.MplexFrameX86_64StepsPart1
import Proofs.MplexFrameX86_64StepsPart0
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.MplexFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem instructionEffect (i : Fin 194) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [12, 16, 20, 36, 42, 44, 50, 53, 65, 66, 68, 72, 82, 85, 88, 90, 92, 97, 113, 144, 155, 166, 169, 184, 185, 190] → canonical (destination i.val s) = true)
    (returning : i.val = 193 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  by_cases h0 : i.val < 36
  · exact instructionEffect0 i s running reserve returning (by omega)
  by_cases h1 : i.val < 72
  · exact instructionEffect1 i s running reserve returning (by omega)
  by_cases h2 : i.val < 108
  · exact instructionEffect2 i s running reserve returning (by omega)
  by_cases h3 : i.val < 144
  · exact instructionEffect3 i s running reserve returning (by omega)
  by_cases h4 : i.val < 180
  · exact instructionEffect4 i s running reserve returning (by omega)
  have bound : i.val < 194 := i.isLt
  exact instructionEffect5 i s running reserve returning (by omega)


end Libp2p.MplexFrame.X86_64
