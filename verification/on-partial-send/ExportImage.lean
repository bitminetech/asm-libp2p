import Requirements.OnPartialSendARM64Equal
import Requirements.OnPartialSendX86_64Equal
import Requirements.OnPartialSendRISCV64Equal
import Requirements.TopicFindARM64Equal
import Requirements.TopicFindX86_64Equal
import Requirements.TopicFindRISCV64Equal
import Requirements.GSSendPartialARM64Equal
import Requirements.GSSendPartialX86_64Equal
import Requirements.GSSendPartialRISCV64Equal
import Lean.Data.Json

open Libp2p.OnPartialSend Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("topic_find-arm64", toJson (Libp2p.TopicFind.ARM64.requirements.image.map UInt8.toNat)),
    ("topic_find-x86_64", toJson (Libp2p.TopicFind.X86_64.requirements.image.map UInt8.toNat)),
    ("topic_find-riscv64", toJson (Libp2p.TopicFind.RISCV64.requirements.image.map UInt8.toNat)),
    ("gs_send_partial-arm64", toJson (Libp2p.GSSendPartial.ARM64.requirements.image.map UInt8.toNat)),
    ("gs_send_partial-x86_64", toJson (Libp2p.GSSendPartial.X86_64.requirements.image.map UInt8.toNat)),
    ("gs_send_partial-riscv64", toJson (Libp2p.GSSendPartial.RISCV64.requirements.image.map UInt8.toNat))]).compress
