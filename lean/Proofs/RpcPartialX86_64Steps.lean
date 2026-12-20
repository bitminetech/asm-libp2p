import Proofs.RpcPartialX86_64StepsPart5
import Proofs.RpcPartialX86_64StepsPart4
import Proofs.RpcPartialX86_64StepsPart3
import Proofs.RpcPartialX86_64StepsPart2
import Proofs.RpcPartialX86_64StepsPart1
import Proofs.RpcPartialX86_64StepsPart0
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcPartial.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem instructionEffect (i : Fin 205) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [7, 18, 46, 49, 51, 61, 67, 69, 71, 73, 76, 79, 82, 85, 88, 91, 93, 105, 109, 113, 116, 139, 146, 160, 162, 177, 183, 196, 198] → canonical (destination i.val s) = true)
    (returning : i.val = 204 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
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
  have bound : i.val < 205 := i.isLt
  exact instructionEffect5 i s running reserve returning (by omega)


end Libp2p.RpcPartial.X86_64
