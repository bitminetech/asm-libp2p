import Proofs.DontwantRISCV64Loop

namespace Libp2p.Dontwant.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
theorem call {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query out stop q)
      s (publicTrace base state query out q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (expected p s out q).mem := by
  obtain ⟨t,start,live,inv⟩ := setup b
  obtain ⟨u,steps,located,found⟩ := traverse (rows := q.entries) b live inv (fun _ h => h) (by simp) b.data.2.2.2.2.2.2.2
  have h33 := store_prefix b 33 located (word := reference q) (ptr := out)
    (.Regidx 17) (.Regidx 12) 0 rfl (BitVec.add_zero _)
    (fun v regs => reg12 v _ (prep_read found.outAt regs (by decide)))
    (fun v regs => reg17 v _ (prep_read found.result regs (by decide)))
  rw [observe33 _ _ _ found.outAt] at h33
  let m34 := stored 33 base (p.physical out) (reference q) u
  have l34 : Live p s base m34 34 := located.stored_next b _ rfl
  obtain ⟨final,run,stable,status,mem⟩ := finish b 34 35 l34 0 rfl rfl rfl (by decide) (by decide)
  refine ⟨final,(start.append steps) _ _ (h33 _ _ run),stable,status,?_⟩
  exact mem.trans (stored_memory (p := p) 33 base out (reference q) found.mem)

end Libp2p.Dontwant.RISCV64
