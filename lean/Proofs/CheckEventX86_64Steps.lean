import Proofs.CheckEventX86_64StepsPart8
import Proofs.CheckEventX86_64StepsPart7
import Proofs.CheckEventX86_64StepsPart6
import Proofs.CheckEventX86_64StepsPart5
import Proofs.CheckEventX86_64StepsPart4
import Proofs.CheckEventX86_64StepsPart3
import Proofs.CheckEventX86_64StepsPart2
import Proofs.CheckEventX86_64StepsPart1
import Proofs.CheckEventX86_64StepsPart0
namespace Libp2p.CheckEvent.X86_64
open X86
set_option maxRecDepth 100000
set_option maxHeartbeats 250000000
set_option linter.unusedSimpArgs false

theorem instructionEffect (i : Fin 323) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [3, 6, 8, 12, 15, 17, 18, 20, 21, 23, 25, 26, 28, 30, 33, 37, 38, 40, 42, 43, 45, 47, 48, 50, 52, 55, 58, 60, 63, 64, 66, 67, 69, 71, 74, 76, 82, 85, 87, 92, 96, 101, 102, 104, 106, 111, 112, 114, 115, 117, 118, 120, 123, 125, 129, 130, 132, 135, 137, 141, 142, 144, 146, 149, 151, 154, 156, 160, 166, 168, 169, 171, 173, 176, 178, 179, 181, 183, 186, 188, 189, 191, 193, 194, 196, 198, 201, 203, 207, 208, 210, 212, 215, 217, 220, 223, 225, 229, 230, 232, 235, 237, 241, 242, 244, 246, 249, 251, 255, 261, 263, 268, 270, 275, 277, 278, 280, 282, 285, 287, 290, 292, 296, 297, 299, 301, 304, 306, 309, 313, 314, 316, 318, 320] → canonical (destination i.val s) = true)
    (returning : i.val = 322 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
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
  by_cases h7 : i.val < 288
  · exact instructionEffect7 i s running reserve returning (by omega)
  have bound : i.val < 323 := i.isLt
  exact instructionEffect8 i s running reserve returning (by omega)


end Libp2p.CheckEvent.X86_64
