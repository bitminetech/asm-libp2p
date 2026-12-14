import Proofs.ConnPendingRISCV64Loop

namespace Libp2p.ConnPending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
theorem call {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q)
      s (publicTrace base state query out q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (expected p s out q).mem := by
  obtain ⟨u,steps,found⟩ := walk b
  have located := found.live
  have h32 := store_prefix b 32 located (word := reference q) (ptr := out)
    (.Regidx 15) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (fun v regs => reg12 v _ (prep_read found.outAt regs (by decide)))
    (fun v regs => reg15 v _ (prep_read found.valueAt regs (by decide)))
  rw [observe32 _ _ _ found.outAt] at h32
  let m33 := stored 32 base (p.physical out) (reference q) u
  have l33 : Live p s base m33 33 := located.stored_next b _ rfl
  obtain ⟨final,run,stable,status,mem⟩ := finish b 33 34 l33 0 rfl rfl rfl (by decide) (by decide)
  refine ⟨final,steps _ _ (h32 _ _ run),stable,status,?_⟩
  exact mem.trans (stored_memory (p := p) 32 base out (reference q) found.mem)

end Libp2p.ConnPending.RISCV64
