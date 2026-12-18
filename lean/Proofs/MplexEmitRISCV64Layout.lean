import Proofs.VarintLengthRISCV64Fetch
import Models.MplexEmitRISCV64
import Proofs.RISCV64LinuxRAM

namespace Libp2p.MplexEmit.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (address_offset region_contains_offset aligned_offset)


set_option maxRecDepth 100000
set_option maxHeartbeats 26000000

open YamuxHeader.RISCV64 (encodingAt)

/-- The emitter uses only four-byte sites. Check the assembled little-endian
words, alignment and Sail width classification in a single traversal. -/
def low (s : Site) := BitVec.append image[s.offset+1]! image[s.offset]!
def whole (s : Site) := BitVec.append
  (BitVec.append image[s.offset+3]! image[s.offset+2]!) (low s)

def checked (s : Site) : Bool :=
  decide (s.offset + 4 ≤ executableExtent ∧ s.offset % 2 = 0 ∧
    s.offset + 4 ≤ image.length ∧ s.encoding = .base (whole s) ∧
    (whole s).setWidth 16 = low s ∧ isRVC (low s) = false ∧
    encodingAt image s.offset = some s.encoding)

private theorem all_checked : sites.all checked = true := by decide +kernel

theorem layout {s : Site} (member : s ∈ sites) :
    s.offset + 4 ≤ executableExtent ∧ s.offset % 2 = 0 ∧
    s.offset + 4 ≤ image.length ∧ s.encoding = .base (whole s) ∧
    (whole s).setWidth 16 = low s ∧ isRVC (low s) = false ∧
    encodingAt image s.offset = some s.encoding :=
  of_decide_eq_true (List.all_eq_true.mp all_checked s member)

end Libp2p.MplexEmit.RISCV64
