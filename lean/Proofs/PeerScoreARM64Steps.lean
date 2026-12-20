import Proofs.PeerScoreARM64StepsPart3
import Proofs.PeerScoreARM64StepsPart2
import Proofs.PeerScoreARM64StepsPart1
import Proofs.PeerScoreARM64StepsPart0
namespace Libp2p.PeerScore.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

theorem evalScalar (base : Word) (s : State) (i : Fin 139)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  by_cases h0 : i.val < 36
  · exact evalScalar0 base s i pc grant (by omega)
  by_cases h1 : i.val < 72
  · exact evalScalar1 base s i pc grant (by omega)
  by_cases h2 : i.val < 108
  · exact evalScalar2 base s i pc grant (by omega)
  have bound : i.val < 139 := i.isLt
  exact evalScalar3 base s i pc grant (by omega)


end Libp2p.PeerScore.ARM64
