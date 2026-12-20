import Proofs.YamuxFrameX86_64StepsPart7
import Proofs.YamuxFrameX86_64StepsPart6
import Proofs.YamuxFrameX86_64StepsPart5
import Proofs.YamuxFrameX86_64StepsPart4
import Proofs.YamuxFrameX86_64StepsPart3
import Proofs.YamuxFrameX86_64StepsPart2
import Proofs.YamuxFrameX86_64StepsPart1
import Proofs.YamuxFrameX86_64StepsPart0
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.YamuxFrame.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem instructionEffect (i : Fin 262) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [12, 65, 67, 70, 80, 83, 90, 93, 104, 107, 108, 111, 112, 132, 163, 174, 185, 188, 203, 204, 209, 212, 216, 219, 221, 223, 229, 236, 238, 244, 253, 258] → canonical (destination i.val s) = true)
    (returning : i.val = 261 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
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
  by_cases h5 : i.val < 216
  · exact instructionEffect5 i s running reserve returning (by omega)
  by_cases h6 : i.val < 252
  · exact instructionEffect6 i s running reserve returning (by omega)
  have bound : i.val < 262 := i.isLt
  exact instructionEffect7 i s running reserve returning (by omega)


end Libp2p.YamuxFrame.X86_64
