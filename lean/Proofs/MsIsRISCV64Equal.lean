import Proofs.MsIsRISCV64Execution
import Proofs.MsIsRISCV64Bound
import Proofs.ByteComparisonRISCV64Equal

namespace Libp2p.MsIs.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open QEvent.RISCV64 (Machine Observation)
open VarintLength.RISCV64 (patchWord address_offset region_contains_offset applyPeerWrites)
open ByteComparison.RISCV64 (jobAddress stackRegion linkSlot writeRegions readJob publicTrace)
set_option maxRecDepth 7000
set_option maxHeartbeats 3500000

variable {c : Call} {p : Placement} {s t u : Machine}


private theorem termination : TerminationClaim := by
  intro c p s e
  obtain ⟨u,path,abi,_⟩ := serial e
  exact ⟨u,path.serial e,abi.2.1,traceBound c⟩

theorem equal : Discv5.Baseline.Equal requirements where
  reference := by
    intro c p s e
    obtain ⟨u,path,_,result,_⟩ := serial e
    exact ⟨u,path.serial e,result⟩
  abi := by
    intro c p s e
    obtain ⟨u,path,abi,_⟩ := serial e
    exact ⟨u,path.serial e,abi⟩
  memorySafety := by
    intro c p s e
    obtain ⟨u,path,_,_,frame⟩ := serial e
    exact ⟨u,path.serial e,frame,path.grants e⟩
  termination := termination
  concurrency := by
    intro c p s e gs count safe
    obtain ⟨u,path,abi,result,_⟩ := serial e
    exact ⟨u,path.serial e,abi,result,path.schedule e [] gs count (by simp) safe⟩
  publicTrace := by
    intro c p s t es et
    obtain ⟨u,a,_⟩ := serial es
    obtain ⟨v,b,_⟩ := serial et
    exact ⟨u,v,a.serial es,b.serial et⟩
  disclosure := by
    intro c p s e
    obtain ⟨u,path,abi,result,frame⟩ := serial e
    exact ⟨u,path.serial e,result,frame,abi.1⟩
  timing := ⟨by decide +kernel, ByteComparison.RISCV64.equal.timing.1,
    ByteComparison.RISCV64.equal.timing.2.1, termination⟩
  effects := by
    intro c p s e
    obtain ⟨u,path,abi,_,frame⟩ := serial e
    exact ⟨u,path.serial e,abi,frame⟩

#print axioms equal

end Libp2p.MsIs.RISCV64
