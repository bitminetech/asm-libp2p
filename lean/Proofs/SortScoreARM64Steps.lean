import Proofs.SortScoreARM64ScalarEntry
import Proofs.SortScoreARM64ScalarSign
import Proofs.SortScoreARM64ScalarKey
import Proofs.SortScoreARM64ScalarInner
import Proofs.SortScoreARM64ScalarPrior
import Proofs.SortScoreARM64ScalarOrder
import Proofs.SortScoreARM64ScalarShift
import Proofs.SortScoreARM64ScalarCopy
namespace Libp2p.SortScore.ARM64
open Arm64
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  have bound : i.val < 58 := i.isLt
  by_cases h9 : i.val < 9
  · exact evalEntry base s i (by omega) pc grant
  by_cases h17 : i.val < 17
  · exact evalSign base s i (by omega) pc grant
  by_cases h26 : i.val < 26
  · exact evalKey base s i (by omega) pc grant
  by_cases h32 : i.val < 32
  · exact evalInner base s i (by omega) pc grant
  by_cases h40 : i.val < 40
  · exact evalPrior base s i (by omega) pc grant
  by_cases h47 : i.val < 47
  · exact evalOrder base s i (by omega) pc grant
  by_cases h53 : i.val < 53
  · exact evalShift base s i (by omega) pc grant
  exact evalCopy base s i (by omega) pc grant

end Libp2p.SortScore.ARM64
