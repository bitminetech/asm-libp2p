import Proofs.QAckedRISCV64Frame
import Proofs.QAckedRISCV64Grants

namespace Libp2p.QAcked.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline
open Discv5.RISCV64.LinuxRAM hiding Placement
open Handle.RISCV64 (Machine)
open QStreamOf.RISCV64 (Observation)
open VarintLength.RISCV64 (patchWord applyPeerWrites applyPeerWrites_regs put_patch_commute
  mappedBytes_peers patchWord_commute_peers address_offset patchWord_mem_congr)
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

variable [placement : Placement] {c : Call} {p : Mapping} {s t u : Machine}
  {saved : Fin 13 → Address} {i j : Fin 48}


theorem placed_equal : Equal placedRequirements where
  reference := by
    intro c p s saved e
    obtain ⟨t,path,h⟩ := serial e
    exact ⟨t,path.run h.pc,h.result⟩
  abi := by
    intro c p s saved e
    obtain ⟨t,path,h⟩ := serial e
    exact ⟨t,path.run h.pc,h.abi⟩
  memorySafety := by
    intro c p s saved e
    obtain ⟨t,path,h⟩ := serial e
    refine ⟨t,path.run h.pc,h.stable.2,?_,grants e⟩
    intro a no
    rw [h.mem]
    exact outside a no
  termination := termination
  concurrency := by
    intro c p s saved e groups length safe
    obtain ⟨t,path,h⟩ := serial e
    exact ⟨t,path.run h.pc,h.abi,h.result,path.schedule h.pc [] groups length (by simp) safe⟩
  publicTrace := by
    intro c p q s t x y es et
    obtain ⟨u,left,a⟩ := serial es
    obtain ⟨v,right,b⟩ := serial et
    exact ⟨u,v,left.run a.pc,right.run b.pc⟩
  disclosure := by
    intro c p s saved e
    obtain ⟨t,path,h⟩ := serial e
    exact ⟨t,path.run h.pc,h.result,h.abi⟩
  timing := ⟨rfl,rfl,termination⟩
  effects := by
    intro c p s saved e
    obtain ⟨t,path,h⟩ := serial e
    exact ⟨t,path.run h.pc,h.stable⟩

omit placement in
theorem placement_equal : PlacementClaim := fun q => @placed_equal q

omit placement in
theorem equal : Equal requirements := placement_equal fixedPlacement

#print axioms equal
#print axioms placement_equal

end Libp2p.QAcked.RISCV64
