import Proofs.PromiseAddRISCV64Loop

namespace Libp2p.PromiseAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Libp2p.VarintLength.RISCV64 (applyPeerWrites mappedBytes_peers)
theorem call {p : Placement} {s : Machine} {base state query stop : Address}
    {q : Request} (b : Boundary p s base state query stop q) :
    ∃ final, ClosedExecution base stop (PeerSafe p base state query stop q)
      s (publicTrace base state query q) final ∧ Stable p s final ∧
      final.regs.get? .x10 = some 0#64 ∧ final.mem = (expected p s query q).mem := by
  have l0 : Live p s base s 0 := ⟨Stable.refl p s,b.image,by simpa [sitePC,siteAt,sites] using b.pc⟩
  have h0 := constant_prefix b l0.stable l0.image 0 l0.pc (.Regidx 13) .x13
    (by decide) rfl 1024 rfl put13
  rw [observe_quiet _ _ _ (by decide)] at h0
  let m1 := writeAdvanced base 0 s .x13 1024#64
  have l1 : Live p s base m1 1 := l0.written .x13 _ rfl rfl
  have h1 := constant_prefix b l1.stable l1.image 1 l1.pc (.Regidx 14) .x14
    (by decide) rfl (-1) rfl put14
  rw [observe_quiet _ _ _ (by decide)] at h1
  let m2 := writeAdvanced base 1 m1 .x14 free
  have l2 : Live p s base m2 2 := l1.written .x14 _ rfl rfl
  have inv : Invariant s m2 state query q.peers.length := by
    constructor <;> simp (disch := decide) only [m2,m1,writeAdvanced,finishAt,prepared,read_put_other,
      read_put,b.statePointer,b.queryPointer,b.valid.2.2.2,capacity] <;> rfl
  obtain ⟨f,run,stable,status,mem⟩ := scan_table b q.peers l2 inv 0 (first _).symm
    (by rw [Nat.zero_add,b.valid.2.2.2]) b.table
  exact ⟨f,h0 _ _ (h1 _ _ run),stable,status,mem⟩

end Libp2p.PromiseAdd.RISCV64
