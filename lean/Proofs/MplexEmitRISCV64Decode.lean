import Proofs.MplexEmitRISCV64Retire
import Proofs.MplexEmitRISCV64DecodeISA
namespace Libp2p.MplexEmit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Libp2p.YamuxHeader.RISCV64 (encodingAt decodeAt)

/-- Sail decodes the exact candidate bytes when the relevant extensions hold. -/
theorem decode_image (bytes : List (BitVec 8)) (m : Machine) (same : bytes = image)
    (_compressed : (currentlyEnabled .Ext_Zca).run m = .ok true m)
    (multiply : (currentlyEnabled .Ext_M).run m = .ok true m)
    (landingPads : (currentlyEnabled .Ext_Zicfilp).run m = .ok false m)
    {site : Site}
    (member : site ∈ sites) :
    decodeAt bytes site.offset m = some (site.encoding.width, .ok site.instr m) := by
  unfold decodeAt
  rw [same, encoding_at member]
  simp [decoded_with_extensions m _compressed multiply landingPads member]


end Libp2p.MplexEmit.RISCV64
