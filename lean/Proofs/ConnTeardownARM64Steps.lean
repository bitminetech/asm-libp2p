import Proofs.ConnTeardownARM64StepsPart5
import Proofs.ConnTeardownARM64StepsPart4
import Proofs.ConnTeardownARM64StepsPart3
import Proofs.ConnTeardownARM64StepsPart2
import Proofs.ConnTeardownARM64StepsPart1
import Proofs.ConnTeardownARM64StepsPart0
set_option maxRecDepth 100000
set_option maxHeartbeats 220000000
namespace Libp2p.ConnTeardown.ARM64
open Arm64
set_option maxRecDepth 10000
set_option maxHeartbeats 140000000
set_option linter.unusedSimpArgs false

theorem evalScalar (base : Word) (s : State) (i : Fin 216)
    (pc : s.pc = address base (4 * i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  by_cases h0 : i.val < 36
  · exact evalScalar0 base s i pc grant (by omega)
  by_cases h1 : i.val < 72
  · exact evalScalar1 base s i pc grant (by omega)
  by_cases h2 : i.val < 108
  · exact evalScalar2 base s i pc grant (by omega)
  by_cases h3 : i.val < 144
  · exact evalScalar3 base s i pc grant (by omega)
  by_cases h4 : i.val < 180
  · exact evalScalar4 base s i pc grant (by omega)
  have bound : i.val < 216 := i.isLt
  exact evalScalar5 base s i pc grant (by omega)


end Libp2p.ConnTeardown.ARM64
