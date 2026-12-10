import Proofs.VarintGetRISCV64Peers

namespace Libp2p.VarintGet.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open VarintPut.RISCV64 (applyPeerWrites)

theorem equal {p : Placement} {s : Machine} {base source extent output stop : Address}
    {bytes : List UInt8} (call : CallInput p s base source extent output stop bytes) (known : KnownGPR s) :
    ∃ events final, Run base stop s events final ∧ Kept s final ∧
      final.regs.get? .PC = some stop ∧ final.regs.get? .x10 = some 0 ∧
      final.mem = resultMemory p s output bytes ∧
      (∀ a, ¬OutputRegion p output a → final.mem[a.toNat]? = s.mem[a.toNat]?) ∧
      events.length ≤ 132 ∧ accesses events = callAccesses source extent output bytes ∧
      (∀ slots : List (List PeerWrite), slots.length = events.length →
        SafeBatch p base source extent output (staged bytes).length slots.flatten →
        ScheduledReturn base stop s slots events (applyPeerWrites final slots.flatten)) := by
  obtain ⟨events, final, run, kept, returned, status, memory, frame, bound, trace⟩ := exact_call call
  refine ⟨events, final, run, kept, returned, status, memory, frame, bound, trace, ?_⟩
  intro slots count safe
  exact run.schedule call.boundary call.returnReg ⟨⟨Stable.refl p s, call.image⟩, known⟩
    (owned_call trace) returned slots count
    (fun batch member w inBatch => safe w (List.mem_flatten.mpr ⟨batch, member, inBatch⟩))

#print axioms equal

end Libp2p.VarintGet.RISCV64
