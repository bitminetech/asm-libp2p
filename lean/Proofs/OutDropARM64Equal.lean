import Proofs.OutDropARM64Concurrency
import Proofs.OutDropARM64Safety
import Proofs.OutDropARM64Trace

namespace Libp2p.OutDrop.ARM64

theorem concurrencyClaim : ConcurrencyClaim := by
  intro base s entry slots size writable safe
  obtain ⟨t, run, abi, result, ambient, perms, frame⟩ := alwaysRetires entry
  exact ⟨t, run, result, run.schedule slots size safe⟩

theorem equal : Discv5.Baseline.Equal requirements :=
  ⟨referenceClaim, abiClaim, memoryClaim, terminationClaim, concurrencyClaim,
   publicTraceClaim, disclosureClaim, timingClaim, effectsClaim⟩

end Libp2p.OutDrop.ARM64
