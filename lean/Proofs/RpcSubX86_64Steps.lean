import Proofs.RpcSubX86_64StepsPart6
import Proofs.RpcSubX86_64StepsPart5
import Proofs.RpcSubX86_64StepsPart4
import Proofs.RpcSubX86_64StepsPart3
import Proofs.RpcSubX86_64StepsPart2
import Proofs.RpcSubX86_64StepsPart1
import Proofs.RpcSubX86_64StepsPart0
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.RpcSub.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 220000000
set_option linter.unusedSimpArgs false

theorem instructionEffect (i : Fin 239) (s : Cpu) (running : s.ms = none)
    (reserve : i.val ∈ [34, 37, 39, 51, 53, 58, 60, 62, 64, 67, 69, 71, 74, 76, 80, 83, 85, 97, 101, 105, 108, 111, 118, 121, 125, 147, 149, 150, 155, 157, 160, 163, 180, 191, 203, 208, 213, 234] → canonical (destination i.val s) = true)
    (returning : i.val = 238 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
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
  have bound : i.val < 239 := i.isLt
  exact instructionEffect6 i s running reserve returning (by omega)


end Libp2p.RpcSub.X86_64
