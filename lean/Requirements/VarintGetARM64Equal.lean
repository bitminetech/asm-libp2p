import Proofs.VarintGetARM64Execution

namespace Libp2p.VarintGet.ARM64

open Arm64

def requirements : Prop :=
  ∀ (base : Word) (s : State) (input : List UInt8), CallInput base s input →
    ∃ final trace, CallResult base s final input trace ∧
      trace.length ≤ 122 ∧
      (∀ reg, PreservedReg reg → final.readReg64 reg = s.readReg64 reg) ∧
      (∀ address, (∀ index < 16, address ≠ s.readReg64 .x2 + BitVec.ofNat 64 index) →
        final.mem.cells address = s.mem.cells address) ∧
      (∀ slots : List (List PeerWrite), slots.length = trace.length →
        (∀ write ∈ slots.flatten, ∀ event ∈ trace, Avoids write.1 event) →
        ScheduledReturn (program base) (s.readReg64 .lr) s trace (patches final slots.flatten))

end Libp2p.VarintGet.ARM64
