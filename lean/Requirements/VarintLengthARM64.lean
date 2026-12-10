import Models.VarintLengthARM64
import Proofs.VarintLength

namespace Libp2p.VarintLength.ARM64

open Arm64

/-- Independently pinned statement for the current preliminary ARM64 invocation claim.
This statement does not include the full section 8 baseline or a confidentiality trace. -/
def ExpectedInvocation : Prop :=
  ∀ {base : BitVec 64} {s : State},
    ImageLoaded base s.mem → s.status = .Running → s.pc = base →
    s.mem.canRead (s.readReg64 .x0) 8 = true →
    s.mem.canWrite (s.readReg64 .x1) 8 = true →
    (∀ (i : Fin 10) (j : Fin 4) (k : Fin 8),
      base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j.val ≠
        s.readReg64 .x1 + BitVec.ofNat 64 k.val) →
    ∃ final n, n ≤ 52 ∧ StepsN (program base) n s final ∧
      (∀ other, StepsN (program base) n s other → other = final) ∧
      final.mem = s.mem.write64 (s.readReg64 .x1)
        (BitVec.ofNat 64 (reference (UInt64.ofBitVec (s.mem.read64 (s.readReg64 .x0))))) ∧
      final.readReg64 .x0 = 0 ∧ final.pc = s.readReg64 .lr ∧
      final.sp = s.sp ∧ final.status = s.status ∧
      (∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → final.regs.read i = s.regs.read i)

end Libp2p.VarintLength.ARM64
