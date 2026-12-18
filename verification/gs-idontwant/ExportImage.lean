import Requirements.GSIDontWantARM64Equal
import Requirements.GSIDontWantX86_64Equal
import Requirements.GSIDontWantRISCV64Equal
import Requirements.GSSendIdsARM64Equal
import Requirements.GSSendIdsX86_64Equal
import Requirements.GSSendIdsRISCV64Equal
import Lean.Data.Json

open Libp2p.GSIDontWant Lean

def main : IO Unit := do
  let arm := ARM64.requirements.image.map UInt8.toNat
  let x86 := X86_64.requirements.image.map UInt8.toNat
  let rv := RISCV64.requirements.image.map UInt8.toNat
  IO.println (Lean.Json.mkObj [("arm64", toJson arm), ("x86_64", toJson x86),
    ("riscv64", toJson rv),
    ("gs_send_ids-arm64", toJson (Libp2p.GSSendIds.ARM64.requirements.image.map UInt8.toNat)),
    ("gs_send_ids-x86_64", toJson (Libp2p.GSSendIds.X86_64.requirements.image.map UInt8.toNat)),
    ("gs_send_ids-riscv64", toJson (Libp2p.GSSendIds.RISCV64.requirements.image.map UInt8.toNat))]).compress
