import Proofs.PeerScoreX86_64StepsPart5
import Proofs.PeerScoreX86_64StepsPart4
import Proofs.PeerScoreX86_64StepsPart3
import Proofs.PeerScoreX86_64StepsPart2
import Proofs.PeerScoreX86_64StepsPart1
import Proofs.PeerScoreX86_64StepsPart0
namespace Libp2p.PeerScore.X86_64
open X86
set_option maxRecDepth 25000
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false

theorem instructionEffect (i : Fin 182) (s : Cpu) (running : s.ms = none)
    (mask : BehaviourPenalty.X86_64.Masked s)
    (reserve : i.val ∈ [16, 22, 28, 36, 42, 53, 64, 69, 75, 82, 86, 87, 89, 91, 97, 101, 126, 131, 134, 135, 137, 139, 149, 154, 164, 170] → canonical (destination i.val s) = true)
    (returning : i.val = 181 → canonical (s.mem.readSize .q s.regs.rsp) = true) :
    X86.step instructions[i.val]! s = effect i s := by
  by_cases h0 : i.val < 36
  · exact instructionEffect0 i s running mask reserve returning (by omega)
  by_cases h1 : i.val < 72
  · exact instructionEffect1 i s running mask reserve returning (by omega)
  by_cases h2 : i.val < 108
  · exact instructionEffect2 i s running mask reserve returning (by omega)
  by_cases h3 : i.val < 144
  · exact instructionEffect3 i s running mask reserve returning (by omega)
  by_cases h4 : i.val < 180
  · exact instructionEffect4 i s running mask reserve returning (by omega)
  have bound : i.val < 182 := i.isLt
  exact instructionEffect5 i s running mask reserve returning (by omega)


end Libp2p.PeerScore.X86_64
