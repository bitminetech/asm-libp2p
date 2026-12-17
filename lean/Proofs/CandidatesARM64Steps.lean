import Proofs.CandidatesARM64ScalarEntry
import Proofs.CandidatesARM64ScalarStream
import Proofs.CandidatesARM64ScalarOutbound
import Proofs.CandidatesARM64ScalarNeed
import Proofs.CandidatesARM64ScalarRefuse
import Proofs.CandidatesARM64ScalarBackoff
import Proofs.CandidatesARM64ScalarScore
import Proofs.CandidatesARM64ScalarPositive
import Proofs.CandidatesARM64ScalarFloor
import Proofs.CandidatesARM64ScalarThreshold
import Proofs.CandidatesARM64ScalarOutput
import Proofs.CandidatesARM64ScalarCopy
namespace Libp2p.Candidates.ARM64
open Arm64
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

theorem evalScalar (base : Word) (s : State) (i : Fin words.length)
    (pc : s.pc = address base (4*i.val)) (grant : allowed s i.val) :
    (program base).evalInst (instructions[i.val]'(by exact i.isLt)) s = scalar base s i.val := by
  have bound : i.val < 81 := i.isLt
  by_cases h8 : i.val < 8
  · exact evalEntry base s i (by omega) pc grant
  by_cases h15 : i.val < 15
  · exact evalStream base s i (by omega) pc grant
  by_cases h20 : i.val < 20
  · exact evalOutbound base s i (by omega) pc grant
  by_cases h27 : i.val < 27
  · exact evalNeed base s i (by omega) pc grant
  by_cases h33 : i.val < 33
  · exact evalRefuse base s i (by omega) pc grant
  by_cases h38 : i.val < 38
  · exact evalBackoff base s i (by omega) pc grant
  by_cases h46 : i.val < 46
  · exact evalScore base s i (by omega) pc grant
  by_cases h53 : i.val < 53
  · exact evalPositive base s i (by omega) pc grant
  by_cases h62 : i.val < 62
  · exact evalFloor base s i (by omega) pc grant
  by_cases h69 : i.val < 69
  · exact evalThreshold base s i (by omega) pc grant
  by_cases h75 : i.val < 75
  · exact evalOutput base s i (by omega) pc grant
  exact evalCopy base s i (by omega) pc grant

end Libp2p.Candidates.ARM64
