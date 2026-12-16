import Requirements.OnPartialScoreARM64Equal
import Requirements.OnPartialScoreX86_64Equal
import Requirements.OnPartialScoreRISCV64Equal
import Requirements.TopicFindARM64Equal
import Requirements.TopicFindX86_64Equal
import Requirements.TopicFindRISCV64Equal
import Requirements.ScoreInvalidARM64Equal
import Requirements.ScoreInvalidX86_64Equal
import Requirements.ScoreInvalidRISCV64Equal
import Requirements.ScoreDeliveryARM64Equal
import Requirements.ScoreDeliveryX86_64Equal
import Requirements.ScoreDeliveryRISCV64Equal
import Requirements.BehaviourPenaltyARM64Equal
import Requirements.BehaviourPenaltyX86_64Equal
import Requirements.BehaviourPenaltyRISCV64Equal
import Lean.Data.Json

open Libp2p.OnPartialScore Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("topic_find-arm64", toJson (Libp2p.TopicFind.ARM64.requirements.image.map UInt8.toNat)),
    ("topic_find-x86_64", toJson (Libp2p.TopicFind.X86_64.requirements.image.map UInt8.toNat)),
    ("topic_find-riscv64", toJson (Libp2p.TopicFind.RISCV64.requirements.image.map UInt8.toNat)),
    ("score_invalid-arm64", toJson (Libp2p.ScoreInvalid.ARM64.requirements.image.map UInt8.toNat)),
    ("score_invalid-x86_64", toJson (Libp2p.ScoreInvalid.X86_64.requirements.image.map UInt8.toNat)),
    ("score_invalid-riscv64", toJson (Libp2p.ScoreInvalid.RISCV64.requirements.image.map UInt8.toNat)),
    ("score_delivery-arm64", toJson (Libp2p.ScoreDelivery.ARM64.requirements.image.map UInt8.toNat)),
    ("score_delivery-x86_64", toJson (Libp2p.ScoreDelivery.X86_64.requirements.image.map UInt8.toNat)),
    ("score_delivery-riscv64", toJson (Libp2p.ScoreDelivery.RISCV64.requirements.image.map UInt8.toNat)),
    ("behaviour_penalty-arm64", toJson (Libp2p.BehaviourPenalty.ARM64.requirements.image.map UInt8.toNat)),
    ("behaviour_penalty-x86_64", toJson (Libp2p.BehaviourPenalty.X86_64.requirements.image.map UInt8.toNat)),
    ("behaviour_penalty-riscv64", toJson (Libp2p.BehaviourPenalty.RISCV64.requirements.image.map UInt8.toNat))]).compress
