import Proofs.CtlIdontwantARM64ScalarEntry
import Proofs.CtlIdontwantARM64ScalarVarint
import Proofs.CtlIdontwantARM64ScalarKey
import Proofs.CtlIdontwantARM64ScalarFixed
import Proofs.CtlIdontwantARM64ScalarResult
import Proofs.CtlIdontwantARM64ScalarBudget
import Proofs.CtlIdontwantARM64ScalarSlot
import Proofs.CtlIdontwantARM64ScalarCopy
namespace Libp2p.CtlIdontwant.ARM64
open Arm64
open PbNext (Word)
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  have bound : i.val < 130 := i.isLt
  by_cases h17 : i.val < 17
  · exact evalEntry base s i (by omega) pc grant
  by_cases h38 : i.val < 38
  · exact evalVarint base s i (by omega) pc grant
  by_cases h55 : i.val < 55
  · exact evalKey base s i (by omega) pc grant
  by_cases h76 : i.val < 76
  · exact evalFixed base s i (by omega) pc grant
  by_cases h92 : i.val < 92
  · exact evalResult base s i (by omega) pc grant
  by_cases h102 : i.val < 102
  · exact evalBudget base s i (by omega) pc grant
  by_cases h115 : i.val < 115
  · exact evalSlot base s i (by omega) pc grant
  exact evalCopy base s i (by omega) pc grant

end Libp2p.CtlIdontwant.ARM64
