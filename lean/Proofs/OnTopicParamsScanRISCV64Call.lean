import Proofs.OnTopicParamsScanRISCV64Loop

namespace Libp2p.OnTopicParamsSearch.RISCV64
open Libp2p.TopicGet.Scan.RISCV64
open Libp2p.TopicFind
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
theorem call {p : Placement} {s : Machine} {base state query out stop : Address}
    {q : Request} (b : Boundary p s base state query out stop q) :
    ∃ u, ClosedExecution base stop (PeerSafe p base state query out stop q) s
      (headerTrace base state query ++
        loopTrace base (proposal query q) (record state q 0) (name q) q.entries) u ∧
      Live p s base u 26 ∧ Found s u state query out q (reference q) := by
  obtain ⟨t,start,live,inv⟩ := setup b
  obtain ⟨u,steps,located,found⟩ := traverse (rows := q.entries) b live inv (fun _ h => h) (by simp) b.data.2.2.2.2
  refine ⟨u,?_,located,found⟩
  simpa only [List.append_nil] using (start.append steps) [] u (.done u)

end Libp2p.OnTopicParamsSearch.RISCV64
