import Proofs.MuxFindRISCV64Loop

namespace Libp2p.MuxFind.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
theorem call {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q)
      s (publicTrace base state query out q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (expected p s out q).mem := by
  obtain ⟨t,start,live,inv,cur⟩ := setup b
  obtain ⟨u,steps,located,found⟩ := traverse b live inv cur (fun _ h => h) b.data.2.2.2.2.2
  have h18 := store_prefix b 18 located (word := reference q) (ptr := out)
    (.Regidx 6) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (fun v regs => reg12 v _ (prep_read found.outAt regs (by decide)))
    (fun v regs => reg6 v _ (prep_read found.result regs (by decide)))
  rw [observe18 _ _ _ found.outAt] at h18
  let m19 := stored 18 base (p.physical out) (reference q) u
  have l19 : Live p s base m19 19 := located.stored_next b _ rfl
  obtain ⟨final,run,stable,status,mem⟩ := finish b 19 20 l19 0 rfl rfl rfl (by decide) (by decide)
  refine ⟨final,(start.append steps) _ _ (h18 _ _ run),stable,status,?_⟩
  exact mem.trans (stored_memory (p := p) 18 base out (reference q) found.mem)

end Libp2p.MuxFind.RISCV64
